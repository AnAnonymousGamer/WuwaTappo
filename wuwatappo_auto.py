"""WuWaTappo background automation. Local CDP only; no system mouse input."""
from __future__ import annotations

import argparse
from abc import ABC, abstractmethod
from contextlib import contextmanager
import base64
import ctypes
from ctypes import wintypes
import hashlib
import json
import logging
import math
import mmap
import os
from pathlib import Path
import socket
import struct
import subprocess
import sys
import time
import urllib.request
import uuid
from urllib.parse import urlsplit, urlencode

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'log'
STATUS = DATA / 'automation-status.json'
TIMESTAMP_FORMAT = '%Y-%m-%d %H:%M:%S'
LOG = DATA / 'automation.log'
MUTEX = 'Local\\WuWaTappoBackgroundAutomation'
POLICY_KEY = r'SOFTWARE\Policies\Microsoft\Edge\WebView2\AdditionalBrowserArguments'
POLICY_NAME = 'WuwaTappo.exe'
APP_VERSION = '1.0.6'
APP_IDS = {'cn': 'com.kuro.wuwatappo.cn', 'global': 'com.kuro.wuwatappo.global'}
CONFIG = ROOT / 'config.json'


QUIT_APP = r"""
(async () => {
  const urls = performance.getEntriesByType('resource').map(r => r.name)
    .filter(u => u.startsWith(location.origin + '/assets/') && /\.js(?:\?|$)/.test(u));
  for (const url of urls) {
    const source = await (await fetch(url)).text();
    const match = source.match(/["'](\.\/quitApp-[\w-]+\.js)["']/);
    if (match) {
      const module = await import(new URL(match[1], url).href);
      // App-owned exit flushes pending clicks before exiting.
      await module.quitApp();
      return true;
    }
  }
  throw new Error('App quit handler not found');
})()
"""


BOOTSTRAP = r"""
(async () => {
  if (window.__TAURI_INTERNALS__?.metadata?.currentWindow?.label !== 'main')
    throw new Error('Not the WuWaTappo main window');
  if (window.__wuwaBackground) return window.__wuwaBackground.snapshot();
  const urls = [...new Set([
    ...[...document.scripts].map(s => s.src),
    ...performance.getEntriesByType('resource').map(r => r.name)
  ])].filter(u => u.startsWith(location.origin + '/assets/') && /\.js(?:\?|$)/.test(u));
  let store, locked, coreSource, coreModule, coreUrl;
  for (const url of urls) {
    const source = await (await fetch(url)).text();
    const match = source.match(/\bglobalStore as ([\w$]+)/);
    if (!match) continue;
    const module = await import(url);
    store = module[match[1]];
    coreSource = source; coreModule = module; coreUrl = url;
    const lockExport = source.match(/\bisForceUpdateLocked as ([\w$]+)/);
    locked = lockExport ? module[lockExport[1]] : null;
    break;
  }
  if (!store || !locked)
    throw new Error('Unsupported app build: main store or update lock unavailable');
  function exported(name) {
    const match = [...coreSource.matchAll(/\b([\w$]+) as ([\w$]+)/g)].find(m => m[1] === name);
    return match ? coreModule[match[2]] : undefined;
  }
  class AppBridge {
    constructor(auth) {
      this.restoreAuth = auth.bootstrapAuthIfInfoToken;
      this.loginMethods = auth.loginMethods;
      this.emit = exported('emit');
      if (typeof this.emit !== 'function') throw new Error('App event emitter unavailable');
      this.api = Object.fromEntries(['getBagList', 'normalizeBagList', 'atlas',
        'normalizeAtlasList', 'normalizeBagRarity', 'compareBagRarityOrder',
        'sortBagAppearancesByRarityAndCollect', 'unwrapApiData', 'synthesisAtlas',
        'synthesisAtlasSame'].map(name => [name, exported(name)]));
    }

    acceptsServer() { return true; }

    async restoreCookie() {
      const getCookie = exported('getCookie');
      if (!getCookie('infoToken')) return false;
      await this.restoreAuth({emitLoginSuccess:true});
      if (!store.isLoggedIn && getCookie('infoToken')) throw new Error('Session restore temporarily unavailable');
      return !!store.isLoggedIn;
    }

    clap() { return this.emit('global-clap-mouse'); }

    async readInventory() {
      return this.api.normalizeBagList(this.api.unwrapApiData(await this.api.getBagList()));
    }

    async readAtlas() {
      return this.api.normalizeAtlasList(this.api.unwrapApiData(await this.api.atlas()));
    }

    async synthesize(mode, ids) {
      const response = mode === 'enhance' ? await this.api.synthesisAtlas(ids) : await this.api.synthesisAtlasSame(ids);
      return this.api.unwrapApiData(response);
    }

    drawHandler(button) {
      const key = Object.getOwnPropertySymbols(button).find(symbol => symbol.description === '_vei');
      const handler = button[key]?.onClick?.value;
      return typeof handler === 'function' ? handler : null;
    }

    openChest(handler) { return handler({stopPropagation() {}}); }
  }

  class CNBridge extends AppBridge {
    static async create() {
      const entry = coreSource.match(/import\(["'](\.\/useLogin-[\w-]+\.js)["']\)\.then\(([\w$]+)=>\2\.([\w$]+)\)/);
      if (!entry) throw new Error('CN v1.0.6 login module not found');
      return new CNBridge((await import(new URL(entry[1], coreUrl).href))[entry[3]]);
    }
  }

  class OSBridge extends AppBridge {
    constructor() {
      super({bootstrapAuthIfInfoToken:exported('bootstrapAuthIfInfoToken'), loginMethods:exported('loginMethods')});
      this.serverIds = [];
    }

    setServers(ids) { this.serverIds = ids; }
    acceptsServer(serverId) { return this.serverIds.includes(serverId); }
    get passwordSupported() { return typeof this.loginMethods?.prepareForeignCharacterSwitch === 'function'; }

    captureSession(previous) {
      const user = store.userInfo;
      try {
        const sdk = JSON.parse(localStorage.getItem('__KrSDK_USER_INFO__') || 'null');
        const query = store.sdkPlayerQuery;
        // Keep the in-memory session after the app clears its SDK storage on
        // expiry. Never keep it if the user has switched account or role.
        if ((!sdk || !query) && previous && matchesSession(previous)) return previous;
        if (!sdk || !query || String(sdk.cuid) !== String(user.cuid) ||
            String(query.cuid) !== String(user.cuid)) return null;
        const playerId = Number(user.player_id), serverId = String(user.server_id || '');
        const channelId = Number(query.channelId);
        if (!Number.isSafeInteger(playerId) || playerId <= 0 || !serverId ||
            query.channelId == null || !Number.isFinite(channelId)) return null;
        // Exact current role only; never choose the first role in the SDK list.
        if (!(query.items || []).some(item => Number(item.playerId) === playerId &&
            String(item.serverId) === serverId)) return null;
        const accessToken = sdk.access_token || localStorage.getItem('__KrSDK_USER_TOKEN__');
        if (!accessToken) return null;
        return {playerId, serverId, query,
          info:{cuid:String(sdk.cuid), puid:String(sdk.puid || sdk.cuid), channelId,
                userId:String(sdk.userId || sdk.userName || sdk.cuid),
                userName:String(sdk.userName || sdk.userId || ''), accessToken}};
      } catch { return null; }
    }

    async restoreSession(saved) {
      await this.loginMethods.handleForeignLogin(saved.info, saved.playerId, saved.serverId);
    }

    async refreshRoles() {
      try {
        await this.loginMethods.prepareForeignCharacterSwitch();
      } finally {
        exported('useForeignRoleSelectDialog')?.().closeForeignRoleSelectDialog({clearPending:true});
      }
    }

    async loginWithPasswordSession(sdk, binding, canLogin) {
      localStorage.setItem('__KrSDK_USER_INFO__', JSON.stringify(sdk));
      localStorage.setItem('__KrSDK_USER_TOKEN__', sdk.access_token);
      if (!await this.loginMethods.prepareForeignCharacterSwitch()) throw new Error('Role query failed');
      if (!canLogin()) return null;
      const query = store.sdkPlayerQuery;
      if (!query || String(query.cuid) !== String(sdk.cuid)) throw new Error('Account query mismatch');
      const roles = (query.items || []).filter(r => this.acceptsServer(String(r.serverId)));
      const role = binding ? roles.find(r => Number(r.playerId) === binding.playerId && String(r.serverId) === binding.serverId)
                           : roles.length === 1 ? roles[0] : null;
      if (!role) return null;
      const info = {cuid:String(sdk.cuid),puid:String(sdk.puid),userId:String(sdk.userId),
        userName:String(sdk.userName),accessToken:sdk.access_token,channelId:Number(query.channelId)};
      if (!Number.isFinite(info.channelId)) throw new Error('Channel unavailable');
      await this.loginMethods.handleForeignLogin(info,Number(role.playerId),String(role.serverId));
      return {info, query, playerId:Number(role.playerId), serverId:String(role.serverId)};
    }

    closeLoginUI() {
      exported('useForeignRoleSelectDialog')?.().closeForeignRoleSelectDialog({clearPending:true});
      exported('dispatchLoginOverlayOpen')?.(false);
    }
  }

  const client = await REGION_BRIDGE;
  const synthesisFns = client.api;
  const clicksPerDraw = 1000;
  let draws = 0, reportPending = false;
  let lastDrawAttempt = 0, busy = false;
  // Secrets leave this closure only through exportSession for local DPAPI storage.
  let session = null, binding = null, authPending = false, autoLogin = false;
  let queryPending = false, nextQuery = 0;
  let accountMismatch = false;
  let authState = 'initializing', authAttempts = 0, authRecoveries = 0, authFailures = 0;
  let authError = null, nextAuth = Date.now() + 15000;
  let updatePending = false, updatePhase = 'idle', updatePercent = null;
  let updateError = null;
  let synthesisJob = null, synthesisNext = null, synthesisStopped = false;
  let synthesisTrigger = 0;
  let observedDrawAccount = store.isLoggedIn ? JSON.stringify(currentBinding()) : null;
  let observedDrawSpend = Number(store.userInfo?.total_click_consume || 0);
  let synthesisState = 'disabled', synthesisError = null;
  let synthesisCollection = [];
  let collectionPending = false, collectionNext = 0;
  let enhanced = 0, sameTier = 0;
  const itemEvents = [];
  const itemEventSession = String(Date.now()) + '-' + Math.random().toString(36).slice(2);
  let itemEventSequence = 0, itemLogPending = Promise.resolve(), itemLogError = null;
  let drawInventory = null, drawInventoryAccount = null;
  function rememberDrawInventory(items, account) {
    if (!store.isLoggedIn || account !== JSON.stringify(currentBinding())) return;
    drawInventory = items.map(item => ({asset_id:item.asset_id, asset_type:item.asset_type,
      asset_name:item.asset_name, quantity:item.quantity}));
    drawInventoryAccount = account;
  }
  function assetName(item) {
    return String(item.asset_name || '').trim().replace(/\.png$/i, '').toLowerCase();
  }
  function itemNovelty(reward, inventory) {
    if (!inventory) throw new Error('Pre-action inventory unavailable');
    const owned = inventory.some(item => Number(item.quantity) > 0 &&
      synthesisType(item) === synthesisType(reward) &&
      (Number(item.asset_id) === Number(reward.asset_id) ||
       (assetName(item) && assetName(item) === assetName(reward))));
    return owned ? 'dup' : 'new';
  }
  function logItem(item, catalog, quantity = 1) {
    const meta = catalog.find(e => Number(e.asset_id) === Number(item.asset_id)) ||
      catalog.find(e => synthesisType(e) === synthesisType(item) && assetName(e) && assetName(e) === assetName(item)) || {};
    const field = name => item[name] ?? meta[name] ?? null;
    const type = synthesisType(item) || synthesisType(meta), filename = field('asset_name');
    const detail = {asset_id:field('asset_id'), asset_code:field('asset_code'),
      name:exported('resolveAssetDisplayName')?.(type, filename) || null,
      asset_name:filename, asset_type:type || null,
      rarity:item.rarity_type ?? field('rarity')};
    if (type === 'character_skin' || type === 'emote') detail.role_id = field('role_id');
    if (type === 'character_skin') detail.series_name = field('series_name');
    return {...detail, quantity};
  }
  function queueItemEvent(type, result, inventory, materials = [], catalog = []) {
    const event = {id:itemEventSession + ':' + (++itemEventSequence), time:Date.now(), type,
      novelty:itemNovelty(result, inventory)};
    // Serialize item events in response order; logItem whitelists public fields.
    itemLogPending = itemLogPending.then(async () => {
      let metadata = catalog;
      try {
        if (!metadata.length && typeof synthesisFns.atlas === 'function')
          metadata = await client.readAtlas();
      } catch { itemLogError = 'item_metadata_unavailable'; }
      const detail = {result:logItem(result, metadata)};
      if (materials.length) detail.materials = materials.map(item => logItem(item, metadata, item.quantity));
      itemEvents.push({...event, detail});
    }).catch(() => { itemLogError = 'item_event_unavailable'; });
  }
  async function getItemEvents() {
    await itemLogPending;
    return itemEvents.slice(0,100);
  }
  function ackItemEvents(ids) {
    const acknowledged = new Set(ids);
    for (let i=itemEvents.length-1; i>=0; i--) if (acknowledged.has(itemEvents[i].id)) itemEvents.splice(i,1);
  }
  function synthesisSupported(options) {
    return Object.entries(synthesisFns).every(([name, fn]) =>
      (!options.auto && !options.enhance && ['atlas','normalizeAtlasList','synthesisAtlas'].includes(name)) ||
      (!options.auto && !options.same_tier && name === 'synthesisAtlasSame') || typeof fn === 'function');
  }
  function synthesisAllowed() {
    return !synthesisStopped && store.isLoggedIn && !locked() && !updatePending &&
      !authPending && !accountMismatch;
  }
  function observeDraw() {
    const account = store.isLoggedIn ? JSON.stringify(currentBinding()) : null;
    const spent = Number(store.userInfo?.total_click_consume || 0);
    if (account !== observedDrawAccount || spent < observedDrawSpend) {
      reportPending = false;
      synthesisCollection = []; collectionNext = 0;
      synthesisTrigger++; synthesisNext = null; synthesisState = 'waiting_draw';
    } else if (account !== null && Number.isFinite(spent) && spent > observedDrawSpend) {
      // The app updates this counter after a successful chest claim, including
      // manual claims. Initial historical totals never arm synthesis.
      synthesisTrigger++; synthesisNext = Date.now() + 30000;
      reportPending = true;
      synthesisState = 'waiting_after_draw'; synthesisError = null;
    }
    observedDrawAccount = account; observedDrawSpend = spent;
  }
  function synthesisType(item) {
    return String(item.asset_type ?? '').trim().replace(/_atlas$/, '');
  }
  function synthesisGroups(items) {
    const f = synthesisFns;
    const groups = new Map(), seen = new Set();
    for (const item of items) {
      const rarity = f.normalizeBagRarity(item.rarity), type = synthesisType(item);
      if (!Number.isSafeInteger(item.asset_id) || item.asset_id <= 0 || seen.has(item.asset_id) ||
          !Number.isSafeInteger(item.quantity) || item.quantity < 1 || !rarity || !type)
        throw new Error('Unsupported inventory');
      seen.add(item.asset_id);
      const key = type + ':' + rarity;
      if (!groups.has(key)) groups.set(key, {type, rarity, items:[], usable:0});
      const group = groups.get(key);
      group.items.push(item); group.usable += item.quantity - 1;
    }
    return [...groups.values()];
  }
  function synthesisMaterials(group, required) {
    const ids = [];
    for (const item of synthesisFns.sortBagAppearancesByRarityAndCollect(group.items)) {
      const count = Math.min(item.quantity - 1, required - ids.length);
      for (let i=0; i<count; i++) ids.push(item.asset_id);
      if (ids.length === required) break;
    }
    return ids.length === required ? ids : null;
  }
  function collectionProgress(items, catalog) {
    const f = synthesisFns, types = new Map();
    // The client's atlas matches normalized asset_name first, then asset_id.
    // asset_code can be shared by different skins; it is not an ownership key.
    const names = new Set(), ids = new Set(), duplicates = new Map();
    for (const item of items) {
      const prefix = synthesisType(item) + ':' + f.normalizeBagRarity(item.rarity) + ':';
      duplicates.set(prefix, (duplicates.get(prefix) || 0) + Math.max(0, item.quantity - 1));
      if (assetName(item)) names.add(prefix + assetName(item));
      ids.add(prefix + item.asset_id);
    }
    for (const entry of catalog) {
      const type = synthesisType(entry), rarity = f.normalizeBagRarity(entry.rarity);
      const name = assetName(entry), id = entry.asset_id;
      if (!type || !rarity || (!name && (!Number.isSafeInteger(id) || id <= 0)))
        throw new Error('Unsupported atlas');
      if (!types.has(type)) types.set(type, new Map());
      const tiers = types.get(type);
      if (!tiers.has(rarity)) tiers.set(rarity, new Map());
      const prefix = type + ':' + rarity + ':';
      const owned = (name && names.has(prefix + name)) || (id > 0 && ids.has(prefix + id));
      const identity = name ? 'name:' + name : 'id:' + id;
      tiers.get(rarity).set(identity, !!owned || tiers.get(rarity).get(identity) === true);
    }
    return [...types].map(([type, tiers]) => {
      const progress = [...tiers].sort(([a],[b]) => f.compareBagRarityOrder(a,b)).map(([rarity, entries]) => {
        const owned = [...entries.values()].filter(Boolean).length;
        const duplicated = duplicates.get(type + ':' + rarity + ':') || 0;
        return {rarity, total:entries.size, owned, duplicated, complete:owned === entries.size};
      });
      return {type, complete:progress.every(t => t.complete), tiers:progress};
    });
  }
  async function refreshCollection(force = false) {
    if (collectionPending || busy || !synthesisAllowed() ||
        (!force && (synthesisCollection.length || Date.now() < collectionNext))) return;
    const account = JSON.stringify(currentBinding());
    collectionPending = true; collectionNext = Date.now() + 30000;
    try {
      const items = await client.readInventory();
      const catalog = await client.readAtlas();
      if (!catalog.length) throw new Error('Atlas unavailable');
      if (!synthesisAllowed() || account !== JSON.stringify(currentBinding())) return;
      synthesisGroups(items);
      synthesisCollection = collectionProgress(items, catalog);
      synthesisError = null;
    } catch (error) {
      synthesisError = Number.isFinite(Number(error?.code)) ? Number(error.code) : 'request_failed';
    } finally { collectionPending = false; }
  }
  function synthesisPlan(items, catalog, options) {
    const groups = synthesisGroups(items), f = synthesisFns;
    const typeOrder = [...new Set(catalog.length ? catalog.map(synthesisType) : groups.map(g => g.type))];
    if (catalog.length) synthesisCollection = collectionProgress(items, catalog);
    const candidates = [];
    for (const group of groups) {
      let mode = options.same_tier ? 'same_tier' : 'enhance';
      if (options.auto) {
        const collection = synthesisCollection.find(c => c.type === group.type);
        const index = collection?.tiers.findIndex(t => t.rarity === group.rarity) ?? -1;
        if (index < 0) throw new Error('Inventory tier missing from atlas');
        if (collection.complete) continue;
        const higherComplete = collection.tiers.slice(0,index).every(t => t.complete);
        if (higherComplete) {
          if (collection.tiers[index].complete) continue;
          mode = 'same_tier';
        }
      } else if (options.enhance && !catalog.some(entry =>
          synthesisType(entry) === group.type &&
          f.compareBagRarityOrder(entry.rarity, group.rarity) < 0)) continue;
      const required = mode === 'enhance' ? 10 : 5;
      if (group.usable >= required) candidates.push({group, mode, required});
    }
    // Prefer upgrades, then the latest atlas's category order and client tier order.
    candidates.sort((a,b) => Number(a.mode === 'same_tier') - Number(b.mode === 'same_tier') ||
      typeOrder.indexOf(a.group.type) - typeOrder.indexOf(b.group.type) ||
      f.compareBagRarityOrder(b.group.rarity, a.group.rarity));
    const chosen = candidates[0];
    return chosen ? {mode:chosen.mode, ids:synthesisMaterials(chosen.group, chosen.required)} : null;
  }
  function beginSynthesis(options) {
    if (!options.auto && !options.enhance && !options.same_tier) {
      synthesisNext = null; synthesisState = 'disabled'; return;
    }
    if (!synthesisSupported(options)) { synthesisState = 'unsupported_app'; return; }
    if (synthesisNext === null) {
      if (synthesisState === 'disabled') synthesisState = 'waiting_draw';
      return;
    }
    if (busy || !synthesisAllowed() || Date.now() < synthesisNext) return;
    busy = true; synthesisState = 'checking'; synthesisError = null;
    const account = JSON.stringify(currentBinding());
    const trigger = synthesisTrigger;
    synthesisJob = (async () => {
      try {
        const items = await client.readInventory();
        let catalog = [];
        if (options.enhance || options.auto) {
          catalog = await client.readAtlas();
          if (!catalog.length) throw new Error('Atlas unavailable');
        }
        observeDraw();
        // A new draw during the read requests restarts the full 30-second wait.
        if (trigger !== synthesisTrigger || !synthesisAllowed() || account !== JSON.stringify(currentBinding())) return;
        const plan = synthesisPlan(items, catalog, options);
        if (!plan) {
          synthesisState = options.auto && synthesisCollection.every(c => c.complete) ? 'collection_complete' : 'waiting_materials';
          synthesisNext = null; return;
        }
        const {ids, mode} = plan;
        synthesisState = mode;
        const materials = [...new Set(ids)].map(id => ({...items.find(item => item.asset_id === id), quantity:ids.filter(value => value === id).length}));
        const result = await client.synthesize(mode, ids);
        queueItemEvent(mode === 'enhance' ? 'ten2one' : 'five2one', result, items, materials, catalog);
        if (mode === 'enhance') enhanced++; else sameTier++;
        reportPending = true;
        observeDraw();
        if (trigger === synthesisTrigger) {
          synthesisState = 'ready'; synthesisNext = Date.now() + 30000;
        }
        const panel = document.querySelectorAll('.synthesis-panel')[0]?.__vueParentComponent;
        if (panel?.type?.__name === 'MainPanelExchangeTab') panel.emit('synthesis-success');
      } catch (error) {
        observeDraw();
        if (trigger === synthesisTrigger) {
          synthesisState = 'waiting_draw'; synthesisNext = null;
        }
        synthesisError = Number.isFinite(Number(error?.code)) ? Number(error.code) : 'request_failed';
      } finally { busy = false; synthesisJob = null; }
    })();
  }
  async function stopAutomation() {
    synthesisStopped = true;
    synthesisNext = null;
    if (synthesisJob) await synthesisJob;
    await itemLogPending;
    autoLogin = false; session = null; authState = 'disabled';
    if (observedOpen && XMLHttpRequest.prototype.open === observedOpen)
      XMLHttpRequest.prototype.open = originalOpen;
  }
  function currentBinding() {
    const u = store.userInfo;
    if (!u?.cuid || !Number.isSafeInteger(Number(u.player_id)) || Number(u.player_id) <= 0 || !u.server_id) return null;
    return {cuid:String(u.cuid), playerId:Number(u.player_id), serverId:String(u.server_id)};
  }
  function configureAuth(enabled, record = null, serverIds = []) {
    client.setServers?.(serverIds);
    if (authState === 'role_selection_required') { authState = 'initializing'; nextAuth = Date.now(); }
    autoLogin = !!enabled;
    if (!enabled) { session = null; binding = null; authState = 'disabled'; return; }
    const current = store.isLoggedIn ? currentBinding() : null;
    binding = [current, record?.binding].find(b => b && client.acceptsServer(b.serverId)) || null;
    session = null;
    if (record?.session && binding && record.session.info?.cuid === binding.cuid &&
        record.session.playerId === binding.playerId && record.session.serverId === binding.serverId)
      session = record.session;
    if (authState === 'disabled' || authState === 'waiting_user') nextAuth = Date.now();
  }
  function matchesSession(saved) {
    return String(store.userInfo?.cuid) === saved.info.cuid &&
      Number(store.userInfo?.player_id) === saved.playerId &&
      String(store.userInfo?.server_id) === saved.serverId;
  }
  function rememberSession() {
    if (!store.isLoggedIn || !autoLogin || authPending) return;
    binding = currentBinding() || binding;
    authState = 'ready'; authFailures = 0; authError = null;
    session = client.captureSession?.(session) ?? null;
  }
  let originalOpen, observedOpen;
  const chestObservers = new WeakMap();
  if (typeof XMLHttpRequest !== 'undefined') {
    originalOpen = XMLHttpRequest.prototype.open;
    observedOpen = function(...args) {
      const previous = chestObservers.get(this);
      if (previous) { this.removeEventListener('load', previous); chestObservers.delete(this); }
      const result = originalOpen.apply(this, args);
      try {
        const path = new URL(String(args[1]), location.href).pathname;
        const requestAccount = JSON.stringify(currentBinding());
        const inventoryBefore = drawInventoryAccount === requestAccount ? drawInventory : null;
        if (['/api/frontend/chests/open','/api/frontend/bags/list'].includes(path) && typeof this.addEventListener === 'function') {
          const observe = () => {
            chestObservers.delete(this);
            try {
              if (this.status < 200 || this.status >= 300) return;
              const envelope = this.responseType === 'json' ? this.response : JSON.parse(this.responseText);
              if (!exported('isApiSuccess')?.(Number(envelope?.code))) return;
              const data = envelope.data ?? envelope.result;
              if (path === '/api/frontend/bags/list') {
                rememberDrawInventory(synthesisFns.normalizeBagList(data), requestAccount);
              } else if (data && Number(data.asset_id) > 0) {
                queueItemEvent('draw', data, inventoryBefore);
              }
            } catch { itemLogError = 'draw_inventory_or_result_unavailable'; }
          };
          chestObservers.set(this, observe);
          this.addEventListener('load', observe, {once:true});
        }
      } catch {}
      return result;
    };
    XMLHttpRequest.prototype.open = observedOpen;
  }
  function retryAuth(error) {
    const code = Number(error?.code);
    authError = Number.isFinite(code) ? code : 'request_failed';
    authFailures++;
    // Match the app's restartOverseasLoginOnAuthError classification.
    if (code === 10002 || code === 10003 || code === 10024) {
      session = null; authState = 'waiting_user'; nextAuth = Infinity;
    } else {
      authState = 'retry_wait'; nextAuth = Date.now() + Math.min(300000, 30000 * 2 ** Math.min(4, authFailures - 1));
    }
  }
  async function recoverAuth() {
    authPending = true; authState = 'recovering'; authAttempts++;
    try {
      if (await client.restoreCookie()) {
        if (!client.acceptsServer(currentBinding()?.serverId)) {
          authState = 'role_selection_required'; return;
        }
        if (binding && JSON.stringify(currentBinding()) !== JSON.stringify(binding)) {
          accountMismatch = true; autoLogin = false; session = null; authState = 'account_mismatch'; return;
        }
        authRecoveries++; authState = 'ready'; return;
      }
      if (!client.restoreSession || !session) { authState = 'waiting_user'; nextAuth = Infinity; return; }
      const saved = session;
      if (!autoLogin) return;
      await client.restoreSession(saved);
      if (!store.isLoggedIn) throw new Error('Login did not restore the account');
      if (!matchesSession(saved)) {
        accountMismatch = true; autoLogin = false; session = null; authState = 'account_mismatch'; return;
      }
      // The normal logout handler cleared this non-secret role query state.
      store.setSdkPlayerQuery(saved.query);
      authRecoveries++; authState = 'ready'; authFailures = 0; authError = null;
    } catch (error) { retryAuth(error); }
    finally { authPending = false; }
  }
  function maintainAuth() {
    if (accountMismatch) { authState = 'account_mismatch'; return; }
    if (!autoLogin) { session = null; authState = 'disabled'; return; }
    if (authPending) return;
    if (authState === 'role_selection_required' && !store.isLoggedIn) return;
    if (store.isLoggedIn) {
      if (!client.acceptsServer(currentBinding()?.serverId)) {
        authState = 'role_selection_required'; return;
      }
      rememberSession(); nextAuth = 0;
      // Cookie-based boot restores userInfo but does not restore the role query.
      if (!session && client.refreshRoles && !store.sdkPlayerQuery && !queryPending && Date.now() >= nextQuery) {
        queryPending = true; nextQuery = Date.now() + 300000;
        client.refreshRoles().then(rememberSession).catch(() => {}).finally(() => {queryPending = false;});
      }
      return;
    }
    if (Date.now() >= nextAuth) void recoverAuth();
  }
  function snapshot() {
    return {
      system: {busy},
      login: {
        logged_in: !!store.isLoggedIn,
        auto: autoLogin,
        state: authState,
        attempts: authAttempts,
        recoveries: authRecoveries,
        cached_session: !!session,
        error_code: authError,
        password_supported: Boolean(client.passwordSupported)
      },
      activity: {
        available_clicks: Number(store.totalClickCount),
        cumulative_clicks: Number(store.cumulativeClickCount),
        total_draws: Math.floor(Number(store.userInfo?.total_click_consume || 0) / clicksPerDraw),
        cooldowns: [...document.querySelectorAll('.reward-countdown__text')].map(e => e.textContent.trim()),
        ready_chests: [...document.querySelectorAll('button.reward-btn')].filter(e => !e.disabled).length
      },
      statistics: {draws, enhance: enhanced, same_tier: sameTier},
      synthesis: {
        state: synthesisState,
        due_in: synthesisNext === null ? null : Math.max(0, Math.ceil((synthesisNext - Date.now()) / 1000)),
        error: synthesisError,
        collection: synthesisCollection
      },
      update: {locked: !!locked(), phase: updatePhase, percent: updatePercent, error: updateError},
      _error: itemLogError ? {logging: itemLogError} : {}
    };
  }
  function login() {
    if (!synthesisStopped && !locked() && !updatePending && !busy) maintainAuth();
    return {logged_in:!!store.isLoggedIn, login_state:authState, update_locked:!!locked(),
      password_login_supported:Boolean(client.passwordSupported)};
  }
  async function report() {
    await itemLogPending;
    await refreshCollection(true);
    reportPending = false;
    return {...snapshot(), report: true};
  }
  async function tick(synthesis, starting = false) {
    if ([synthesis.enhance, synthesis.same_tier, synthesis.auto].filter(Boolean).length > 1)
      throw new Error('Synthesis modes are mutually exclusive');
    if (synthesisStopped) return snapshot();
    observeDraw();
    if (locked() || updatePending || busy) return snapshot();
    if (!store.isLoggedIn || (autoLogin && !client.acceptsServer(currentBinding()?.serverId)) || authPending || ['account_mismatch','role_selection_required'].includes(authState)) return snapshot();
    if (starting || reportPending) {
      if (synthesisNext === null || (!synthesis.enhance && !synthesis.same_tier && !synthesis.auto)) beginSynthesis(synthesis);
      return report();
    }
    await client.clap();
    // Let Vue update button readiness before invoking its handler.
    await Promise.resolve();
    if (!busy && store.totalClickCount >= clicksPerDraw && Date.now() - lastDrawAttempt > 15000) {
      const button = [...document.querySelectorAll('button.reward-btn')].find(e => !e.disabled);
      if (button) {
        const handler = client.drawHandler(button);
        if (!handler) throw new Error('Original reward handler not found');
        lastDrawAttempt = Date.now();
        busy = true;
        const spentBefore = Number(store.userInfo?.total_click_consume || 0);
        try {
          const drawAccount = JSON.stringify(currentBinding());
          rememberDrawInventory(await client.readInventory(), drawAccount);
          if (!store.isLoggedIn || locked() || synthesisStopped || drawAccount !== JSON.stringify(currentBinding())) return snapshot();
          // Satisfy Vue's stop modifier without dispatching an event.
          await client.openChest(handler);
          if (Number(store.userInfo?.total_click_consume || 0) > spentBefore) draws++;
        } finally { observeDraw(); busy = false; }
      }
    }
    beginSynthesis(synthesis);
    if (synthesisJob) await synthesisJob;
    if (reportPending) return report();
    await refreshCollection();
    return snapshot();
  }
  function exportSession() {
    return autoLogin && !accountMismatch && binding ? {binding, session} : null;
  }
  function beginPasswordLogin(sdk) {
    if (!autoLogin || accountMismatch || authPending || store.isLoggedIn || locked()) return false;
    if (!client.passwordSupported) return false;
    if (binding && binding.cuid !== String(sdk.cuid)) {
      accountMismatch = true; authState = 'account_mismatch'; return false;
    }
    authPending = true; authState = 'recovering'; authAttempts++;
    (async () => {
      try {
        const result = await client.loginWithPasswordSession(sdk, binding, () => autoLogin);
        if (!autoLogin) return;
        if (!result) { authState = 'role_selection_required'; return; }
        const {info, playerId, serverId} = result;
        const selected = currentBinding();
        if (!store.isLoggedIn || !selected || selected.cuid !== info.cuid ||
            selected.playerId !== playerId || selected.serverId !== serverId) {
          accountMismatch = true; authState = 'account_mismatch'; return;
        }
        binding = selected;
        session = result;
        authRecoveries++; authFailures = 0; authError = null; authState = 'ready';
      } catch (error) { retryAuth(error); }
      finally {
        authPending = false;
        client.closeLoginUI();
      }
    })();
    return true;
  }
  function beginUpdate() {
    if (!locked() || updatePending || busy || authPending) return false;
    const install = exported('requestAppUpdateInstall');
    if (typeof install !== 'function') throw new Error('Official updater unavailable');
    updatePending = true; updatePhase = 'requested'; updateError = null;
    Promise.resolve().then(() => install(progress => {
      updatePhase = ['downloading','installing'].includes(progress.phase) ? progress.phase : 'requested';
      updatePercent = Number.isFinite(progress.percent) ? progress.percent : null;
    })).then(() => {updatePhase = 'restarting';}).catch(() => {
      updateError = 'official_update_failed'; updatePhase = 'failed'; updatePending = false;
    });
    return true;
  }
  window.__wuwaBackground = {snapshot, login, tick, stopAutomation,
    configureAuth, exportSession, beginPasswordLogin, beginUpdate, getItemEvents, ackItemEvents};
  return snapshot();
})()
"""


GLOBAL_LOGIN_SERVERS = {
    'america': ['591d6af3a3090d8ea00d8f86cf6d7501'],
    'europe': ['6eb2a235b30d05efd77bedb5cf60999e'],
    'asia': ['86d52186155b148b5c138ceb41be9650'],
    'hmt': ['919752ae5ea09c1ced910dd668a63ffb', 'e2cbdad7edbf0d6adf477fce250bf0ea'],
    'sea': ['10cd7254d57e58ae560b15d51e34b4c8', '237ef57ab0a8b33f31f8b51ccab6eb52'],
}


def credential_key(credentials):
    if not credentials:
        return None
    return hashlib.sha256(json.dumps(credentials, sort_keys=True).encode()).hexdigest()


def protect_session(data, decrypt=False):
    """DPAPI current-user scope, with no UI or machine-wide key."""
    class Blob(ctypes.Structure):
        _fields_ = [('size', wintypes.DWORD), ('data', ctypes.POINTER(ctypes.c_ubyte))]
    buffer = ctypes.create_string_buffer(data)
    source = Blob(len(data), ctypes.cast(buffer, ctypes.POINTER(ctypes.c_ubyte)))
    result = Blob()
    crypt = ctypes.WinDLL('crypt32', use_last_error=True)
    func = crypt.CryptUnprotectData if decrypt else crypt.CryptProtectData
    func.argtypes = [ctypes.POINTER(Blob), ctypes.c_void_p, ctypes.c_void_p,
                     ctypes.c_void_p, ctypes.c_void_p, wintypes.DWORD, ctypes.POINTER(Blob)]
    if not func(ctypes.byref(source), None, None, None, None, 1, ctypes.byref(result)):
        raise RuntimeError('Session encryption unavailable')
    try:
        return ctypes.string_at(result.data, result.size)
    finally:
        kernel = ctypes.WinDLL('kernel32', use_last_error=True)
        kernel.LocalFree.argtypes = [ctypes.c_void_p]
        kernel.LocalFree(result.data)


def close_handle(handle):
    kernel = ctypes.WinDLL('kernel32', use_last_error=True)
    kernel.CloseHandle.argtypes = [wintypes.HANDLE]
    kernel.CloseHandle(handle)


def mutex_exists(name):
    kernel = ctypes.WinDLL('kernel32', use_last_error=True)
    kernel.OpenMutexW.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.LPCWSTR]
    kernel.OpenMutexW.restype = wintypes.HANDLE
    handle = kernel.OpenMutexW(0x100000, False, name)
    if handle:
        close_handle(handle)
        return True
    error = ctypes.get_last_error()
    if error not in (0, 2):
        raise ctypes.WinError(error)
    return False


def acquire_mutex(name):
    kernel = ctypes.WinDLL('kernel32', use_last_error=True)
    kernel.CreateMutexW.argtypes = [ctypes.c_void_p, wintypes.BOOL, wintypes.LPCWSTR]
    kernel.CreateMutexW.restype = wintypes.HANDLE
    handle = kernel.CreateMutexW(None, False, name)
    if not handle:
        raise ctypes.WinError(ctypes.get_last_error())
    if ctypes.get_last_error() == 183:
        kernel.CloseHandle.argtypes = [wintypes.HANDLE]
        kernel.CloseHandle(handle)
        raise RuntimeError(f'Mutex is already in use: {name}')
    return handle


def processes_for_executable(executable):
    """Only return processes with the exact selected executable path."""
    kernel = ctypes.WinDLL('kernel32', use_last_error=True)
    class Entry(ctypes.Structure):
        _fields_ = [('size', wintypes.DWORD), ('usage', wintypes.DWORD),
                    ('pid', wintypes.DWORD), ('heap', ctypes.c_size_t),
                    ('module', wintypes.DWORD), ('threads', wintypes.DWORD),
                    ('parent', wintypes.DWORD), ('priority', wintypes.LONG),
                    ('flags', wintypes.DWORD), ('exe', wintypes.WCHAR * 260)]
    kernel.CreateToolhelp32Snapshot.argtypes = [wintypes.DWORD, wintypes.DWORD]
    kernel.CreateToolhelp32Snapshot.restype = wintypes.HANDLE
    kernel.Process32FirstW.argtypes = kernel.Process32NextW.argtypes = [wintypes.HANDLE, ctypes.POINTER(Entry)]
    kernel.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
    kernel.OpenProcess.restype = wintypes.HANDLE
    kernel.QueryFullProcessImageNameW.argtypes = [wintypes.HANDLE, wintypes.DWORD,
                                               wintypes.LPWSTR, ctypes.POINTER(wintypes.DWORD)]
    snapshot = kernel.CreateToolhelp32Snapshot(2, 0)
    if snapshot == ctypes.c_void_p(-1).value:
        raise ctypes.WinError(ctypes.get_last_error())
    result = []
    expected = os.path.normcase(str(executable.resolve()))
    try:
        entry = Entry(); entry.size = ctypes.sizeof(entry)
        more = kernel.Process32FirstW(snapshot, ctypes.byref(entry))
        while more:
            if entry.exe.lower() == executable.name.lower():
                handle = kernel.OpenProcess(0x1000, False, entry.pid)
                if not handle:
                    raise ctypes.WinError(ctypes.get_last_error())
                try:
                    buf = ctypes.create_unicode_buffer(32768); size = wintypes.DWORD(len(buf))
                    if not kernel.QueryFullProcessImageNameW(handle, 0, buf, ctypes.byref(size)):
                        raise ctypes.WinError(ctypes.get_last_error())
                    if os.path.normcase(str(Path(buf.value).resolve())) == expected:
                        result.append(entry.pid)
                finally:
                    close_handle(handle)
            more = kernel.Process32NextW(snapshot, ctypes.byref(entry))
    finally:
        close_handle(snapshot)
    return result


def process_is_elevated(pid):
    kernel = ctypes.WinDLL('kernel32', use_last_error=True)
    advapi = ctypes.WinDLL('advapi32', use_last_error=True)
    kernel.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
    kernel.OpenProcess.restype = wintypes.HANDLE
    advapi.OpenProcessToken.argtypes = [wintypes.HANDLE, wintypes.DWORD, ctypes.POINTER(wintypes.HANDLE)]
    advapi.GetTokenInformation.argtypes = [wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p,
                                         wintypes.DWORD, ctypes.POINTER(wintypes.DWORD)]
    process = kernel.OpenProcess(0x1000, False, pid)
    if not process:
        raise ctypes.WinError(ctypes.get_last_error())
    token = wintypes.HANDLE()
    try:
        if not advapi.OpenProcessToken(process, 8, ctypes.byref(token)):
            raise ctypes.WinError(ctypes.get_last_error())
        elevated, size = wintypes.DWORD(), wintypes.DWORD()
        if not advapi.GetTokenInformation(token, 20, ctypes.byref(elevated), ctypes.sizeof(elevated), ctypes.byref(size)):
            raise ctypes.WinError(ctypes.get_last_error())
        return bool(elevated.value)
    finally:
        if token:
            close_handle(token)
        close_handle(process)


def file_version(path):
    library = ctypes.WinDLL('version', use_last_error=True)
    library.GetFileVersionInfoSizeW.argtypes = [wintypes.LPCWSTR, ctypes.c_void_p]
    library.GetFileVersionInfoW.argtypes = [wintypes.LPCWSTR, wintypes.DWORD, wintypes.DWORD, ctypes.c_void_p]
    library.VerQueryValueW.argtypes = [ctypes.c_void_p, wintypes.LPCWSTR, ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(wintypes.UINT)]
    size = library.GetFileVersionInfoSizeW(str(path), None)
    if not size:
        return None
    data = ctypes.create_string_buffer(size)
    if not library.GetFileVersionInfoW(str(path), 0, size, data):
        return None
    pointer, length = ctypes.c_void_p(), wintypes.UINT()
    if not library.VerQueryValueW(data, '\\', ctypes.byref(pointer), ctypes.byref(length)) or length.value < 16:
        return None
    _, _, high, low = struct.unpack('<4I', ctypes.string_at(pointer, 16))
    return '.'.join(str(x) for x in (high >> 16, high & 65535, low >> 16, low & 65535))


def ensure_port_free(port):
    # A closed local endpoint can time out under host firewall rules. Binding
    # checks actual ownership without interpreting a timeout as occupancy.
    with socket.socket() as probe:
        if hasattr(socket, 'SO_EXCLUSIVEADDRUSE'):
            probe.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
        try:
            probe.bind(('127.0.0.1', port))
        except OSError as error:
            raise RuntimeError(f'Local port {port} is already in use') from error


def available_port():
    with socket.socket() as probe:
        probe.bind(('127.0.0.1', 0))
        return probe.getsockname()[1]


def command_hint(command, stream=None):
    stream = sys.stdout if stream is None else stream
    return f'\033[32m{command}\033[0m' if stream and stream.isatty() else command


class LoginRequired(RuntimeError):
    def __init__(self, code):
        self.code = code
        super().__init__('Interactive login required')


class ItemLogHandler(logging.FileHandler):
    def handleError(self, record):
        raise  # Keep the event pending until its line is actually written.

    @classmethod
    def configure_logging(cls):
        handler = cls(LOG, mode='a', encoding='utf-8')
        handler.setFormatter(logging.Formatter('%(message)s'))
        logger = logging.getLogger('wuwatappo.items')
        for previous in logger.handlers[:]:
            logger.removeHandler(previous)
            previous.close()
        logger.setLevel(logging.INFO)
        logger.propagate = False
        logger.addHandler(handler)


class RuntimeState:
    def __init__(self, path):
        self.path = path
        self.name = MUTEX + 'Status' + hashlib.sha256(str(path.resolve()).encode()).hexdigest()[:16]
        # The worker and CLI share live status and stop requests without touching the snapshot file.
        self.live = mmap.mmap(-1, 1024 * 1024, tagname=self.name + 'Live')

    @contextmanager
    def status_document(self, write=False, persist=False):
        kernel = ctypes.WinDLL('kernel32', use_last_error=True)
        kernel.CreateMutexW.argtypes = [ctypes.c_void_p, wintypes.BOOL, wintypes.LPCWSTR]
        kernel.CreateMutexW.restype = wintypes.HANDLE
        kernel.WaitForSingleObject.argtypes = [wintypes.HANDLE, wintypes.DWORD]
        kernel.ReleaseMutex.argtypes = [wintypes.HANDLE]
        handle = kernel.CreateMutexW(None, False, self.name)
        if not handle:
            raise ctypes.WinError(ctypes.get_last_error())
        acquired = False
        try:
            result = kernel.WaitForSingleObject(handle, 10000)
            if result not in (0, 0x80):
                raise RuntimeError('Status file is busy')
            acquired = True
            size = struct.unpack_from('<I', self.live)[0]
            if size:
                document = json.loads(self.live[4:4 + size])
            elif self.path.exists():
                document = json.loads(self.path.read_bytes())
            else:
                document = {}
            if not isinstance(document, dict):
                raise ValueError('Invalid status file')
            yield document
            if write:
                data = json.dumps(document, ensure_ascii=False, separators=(',', ':')).encode('utf-8')
                self.live[:4 + len(data)] = struct.pack('<I', len(data)) + data
            if persist:
                self.path.parent.mkdir(exist_ok=True)
                payload = json.dumps(document, ensure_ascii=False, indent=2).encode('utf-8')
                with self.path.open('r+b' if self.path.exists() else 'w+b') as stream:
                    stream.write(payload)
                    stream.truncate()
                    stream.flush()
                    os.fsync(stream.fileno())
        finally:
            if acquired:
                kernel.ReleaseMutex(handle)
            close_handle(handle)

    def read_runtime(self):
        with self.status_document() as document:
            return document.get('_runtime', {})

    def write_status(self, *, state, port, executable, snapshot=None, password_state=None, error=None,
                     persist=False, **system):
        snapshot = snapshot or {}
        status = {
            'system': {
                'state': state, 'pid': os.getpid(), 'elevated': bool(ctypes.windll.shell32.IsUserAnAdmin()),
                'executable': executable, 'port': port, **system, **snapshot.get('system', {}),
                'updated_at': time.strftime(TIMESTAMP_FORMAT),
            },
            'login': dict(snapshot.get('login', {})),
            'activity': snapshot.get('activity', {}),
            'statistics': snapshot.get('statistics', {}),
            'synthesis': snapshot.get('synthesis', {}),
            'update': snapshot.get('update', {}),
        }
        if password_state is not None:
            status['login']['password_state'] = password_state
        with self.status_document(write=True, persist=persist) as document:
            status['_runtime'] = document.get('_runtime', {})
            status['_error'] = {**snapshot.get('_error', {}), **(error or {})}
            document.clear()
            document.update(status)

    def update_runtime(self, **values):
        with self.status_document(write=True) as document:
            runtime = document.setdefault('_runtime', {})
            for key, value in values.items():
                if value is None:
                    runtime.pop(key, None)
                else:
                    runtime[key] = value

    def stop_requested(self):
        return self.read_runtime().get('stop_requested', False)

    def read_status(self):
        with self.status_document() as document:
            return {key: value for key, value in document.items() if key != '_runtime'}

    def read_system(self):
        with self.status_document() as document:
            return document.get('system', {})

    def active_port(self):
        port = self.read_system().get('port')
        if type(port) is not int or not 1 <= port <= 65535:
            raise RuntimeError(f'No debug connection available; run {command_hint("start", sys.stderr)} first')
        return port


class CDP:
    """Small synchronous RFC6455/CDP client; never uses environment proxies."""

    def __init__(self, url):
        u = urlsplit(url)
        if u.scheme != "ws" or u.hostname not in ("127.0.0.1", "localhost"):
            raise ValueError("Only local WebView debugging connections are allowed")
        self.sock = socket.create_connection((u.hostname, u.port), timeout=15)
        self.seq = 0
        self.buffer = b""
        key = base64.b64encode(os.urandom(16)).decode()
        request = (f"GET {u.path} HTTP/1.1\r\nHost: {u.netloc}\r\n"
                   f"Upgrade: websocket\r\nConnection: Upgrade\r\n"
                   f"Sec-WebSocket-Key: {key}\r\nSec-WebSocket-Version: 13\r\n\r\n")
        self.sock.sendall(request.encode())
        while b"\r\n\r\n" not in self.buffer:
            chunk = self.sock.recv(4096)
            if not chunk:
                raise ConnectionError("WebSocket handshake closed")
            self.buffer += chunk
        header, self.buffer = self.buffer.split(b"\r\n\r\n", 1)
        expected = base64.b64encode(hashlib.sha1(
            (key + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").encode()).digest())
        if b" 101 " not in header.split(b"\r\n")[0] or expected not in header:
            self.close()
            raise ConnectionError("Invalid WebSocket handshake")

    @staticmethod
    def targets(port):
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        with opener.open(f"http://127.0.0.1:{port}/json/list", timeout=3) as response:
            return json.load(response)

    def close(self):
        self.sock.close()

    def _read(self, count):
        while len(self.buffer) < count:
            chunk = self.sock.recv(max(4096, count - len(self.buffer)))
            if not chunk:
                raise ConnectionError("WebView connection closed")
            self.buffer += chunk
        data, self.buffer = self.buffer[:count], self.buffer[count:]
        return data

    def _send(self, data, opcode=1):
        mask = os.urandom(4)
        length = len(data)
        head = bytes([0x80 | opcode])
        if length < 126:
            head += bytes([0x80 | length])
        elif length < 65536:
            head += b"\xfe" + struct.pack("!H", length)
        else:
            head += b"\xff" + struct.pack("!Q", length)
        payload = bytes(b ^ mask[i % 4] for i, b in enumerate(data))
        self.sock.sendall(head + mask + payload)

    def _message(self):
        parts = []
        while True:
            a, b = self._read(2)
            length = b & 127
            if length == 126:
                length = struct.unpack("!H", self._read(2))[0]
            elif length == 127:
                length = struct.unpack("!Q", self._read(8))[0]
            if length > 32 * 1024 * 1024:
                raise ValueError("Oversized WebSocket frame")
            mask = self._read(4) if b & 128 else None
            data = self._read(length)
            if mask:
                data = bytes(x ^ mask[i % 4] for i, x in enumerate(data))
            opcode = a & 15
            if opcode == 8:
                raise ConnectionError("WebView closed WebSocket")
            if opcode == 9:
                self._send(data, 10)
                continue
            if opcode == 10:
                continue
            parts.append(data)
            if a & 128:
                return json.loads(b"".join(parts))

    def call(self, method, **params):
        self.seq += 1
        self._send(json.dumps({"id": self.seq, "method": method, "params": params}).encode())
        while True:
            reply = self._message()
            if reply.get("id") == self.seq:
                if "error" in reply:
                    raise RuntimeError(reply["error"])
                return reply.get("result", {})

    def evaluate(self, expression):
        result = self.call("Runtime.evaluate", expression=expression,
                           returnByValue=True, awaitPromise=True)
        if "exceptionDetails" in result:
            raise RuntimeError(result["exceptionDetails"].get("exception", {}).get(
                "description", str(result["exceptionDetails"])))
        return result.get("result", {}).get("value")


class UpdateGuard:
    def __init__(self, executable, clock=time.time):
        self.executable, self.clock = executable, clock
        self.started = None
        self.version = None
        self.next_attempt = 0

    @property
    def active(self):
        return self.started is not None

    def begin(self):
        self.version = file_version(self.executable)
        self.started = self.clock()

    @staticmethod
    def installer_running():
        """Observe only; never terminate an installer while it is writing files."""
        class Entry(ctypes.Structure):
            _fields_ = [('size', wintypes.DWORD), ('usage', wintypes.DWORD), ('pid', wintypes.DWORD),
                        ('heap', ctypes.c_size_t), ('module', wintypes.DWORD), ('threads', wintypes.DWORD),
                        ('parent', wintypes.DWORD), ('priority', wintypes.LONG),
                        ('flags', wintypes.DWORD), ('exe', wintypes.WCHAR * 260)]
        kernel = ctypes.WinDLL('kernel32', use_last_error=True)
        kernel.CreateToolhelp32Snapshot.argtypes = [wintypes.DWORD, wintypes.DWORD]
        kernel.CreateToolhelp32Snapshot.restype = wintypes.HANDLE
        kernel.Process32FirstW.argtypes = kernel.Process32NextW.argtypes = [wintypes.HANDLE, ctypes.POINTER(Entry)]
        snapshot = kernel.CreateToolhelp32Snapshot(2, 0)
        if snapshot == ctypes.c_void_p(-1).value:
            raise ctypes.WinError(ctypes.get_last_error())
        try:
            entry = Entry(); entry.size = ctypes.sizeof(entry)
            more = kernel.Process32FirstW(snapshot, ctypes.byref(entry))
            while more:
                name = entry.exe.casefold()
                if 'wuwatappo' in name and ('setup' in name or 'installer' in name):
                    return True
                more = kernel.Process32NextW(snapshot, ctypes.byref(entry))
        finally:
            close_handle(snapshot)
        return False

    def waiting(self):
        if self.installer_running():
            return 'update_needs_attention' if self.active and self.clock() - self.started > 900 else 'updating'
        if self.active and self.clock() - self.started < 30:
            return 'restarting_after_update'
        return None

    def connected(self, update):
        if not self.active:
            return
        now = self.clock()
        elapsed = now - self.started
        phase = update['phase']
        version_changed = not update['locked'] and file_version(self.executable) != self.version
        if version_changed or phase == 'failed' or elapsed > 900 or (phase == 'idle' and elapsed > 30):
            self.started = self.version = None
            self.next_attempt = now + 300


class Client(ABC):
    identifier: str
    folder: str
    flags: tuple[str, ...]
    domestic: bool
    session_field: str
    bridge: str

    @abstractmethod
    def login_credentials(self, credentials, config):
        """Select the login settings for this installation."""

    @abstractmethod
    def server_ids(self):
        """Return the role server IDs accepted by this client."""

    @abstractmethod
    def password_login(self, state):
        """Handle an expired session after native recovery finishes."""

    def __init__(self, args, state):
        self.state = state
        self.args = args
        self.bootstrap = BOOTSTRAP.replace('REGION_BRIDGE', self.bridge)
        self.webview = None
        self.credentials = self.key = None
        self.config_checked = self.session_checked = float('-inf')
        self.configured = False
        self.was_logged_in = None
        self.session_digest = None
        self.password_retry = self.password_failures = 0
        self.password_state = 'disabled'
        self.written_events = set()

    def find_main(self, port):
        for target in CDP.targets(port):
            if target.get('type') != 'page':
                continue
            u = urlsplit(target.get('url', ''))
            if u.hostname != 'tauri.localhost':
                continue
            client = CDP(target['webSocketDebuggerUrl'])
            try:
                label = client.evaluate('window.__TAURI_INTERNALS__?.metadata?.currentWindow?.label')
                if label == 'main':
                    identifier = client.evaluate("window.__TAURI_INTERNALS__.invoke('plugin:app|identifier')")
                    if identifier == self.identifier:
                        return client
            except Exception:
                client.close()
                raise
            client.close()
        raise RuntimeError('WuWaTappo main WebView is not available')

    def connect(self):
        if self.webview is None:
            self.webview = self.find_main(self.args.port)
            self.webview.evaluate(self.bootstrap)
            self.configured = False

    def disconnect(self):
        if self.webview:
            self.webview.close()
            self.webview = None

    def login(self):
        now = time.monotonic()
        if now - self.config_checked >= 5:
            credentials = self.read_credentials()
            key = credential_key(credentials)
            if key != self.key:
                self.credentials, self.key = credentials, key
                self.configured = False
                self.session_digest = None
                self.password_retry = self.password_failures = 0
                self.password_state = 'ready' if credentials else 'disabled'
            self.config_checked = now
        if not self.configured:
            config = (bool(self.credentials), self.load_session(), self.server_ids())
            arguments = ','.join(json.dumps(value) for value in config)
            self.webview.evaluate(f'window.__wuwaBackground.configureAuth({arguments})')
            self.configured = True
        state = self.webview.evaluate('window.__wuwaBackground.login()')
        logged_in = state['logged_in']
        if logged_in and (self.was_logged_in is False or
                          (self.was_logged_in is None and 'last_login' not in self.state.read_runtime())):
            self.state.update_runtime(last_login=time.strftime(TIMESTAMP_FORMAT))
        self.was_logged_in = logged_in
        if self.credentials and now - self.session_checked >= 10:
            self.persist_session()
            self.session_checked = now
        if state['logged_in'] and state['login_state'] == 'ready':
            self.password_state = 'ready'
            self.password_retry = self.password_failures = 0
        elif state['login_state'] == 'role_selection_required':
            self.password_state = 'role_selection_required'
        elif (self.credentials and not state['logged_in'] and not state['update_locked']
              and state['login_state'] == 'waiting_user' and now >= self.password_retry):
            self.password_login(state)
        elif not state['logged_in'] and self.password_state == 'ready':
            self.password_state = 'waiting_session'

    def persist_session(self):
        session = self.webview.evaluate('window.__wuwaBackground.exportSession()')
        digest = hashlib.sha256(json.dumps(session, sort_keys=True).encode()).digest()
        if digest != self.session_digest:
            self.save_session(session)
            self.session_digest = digest

    def tick(self, starting=False):
        options = dict(enhance=self.args.enhance, same_tier=self.args.same_tier, auto=self.args.auto)
        return self.webview.evaluate(f'window.__wuwaBackground.tick({json.dumps(options)}, {json.dumps(starting)})')

    def begin_update(self):
        return self.webview.evaluate('window.__wuwaBackground.beginUpdate()')

    def is_running(self):
        return bool(processes_for_executable(self.locate_app()))

    def status(self):
        executable = self.locate_app()
        state = self.state.read_status()
        system = state.setdefault('system', {})
        recorded = system.get('executable')
        selected = not recorded or Path(recorded) == executable
        if not selected:
            system = {'state': 'stopped', 'executable': str(executable)}
            state = {'system': system}
        system.update(worker_running=selected and mutex_exists(MUTEX), app_running=bool(processes_for_executable(executable)))
        if not system['worker_running']:
            system['state'] = 'stopped'
        return state

    def check(self):
        self.locate_app()
        webview = self.find_main(self.state.active_port())
        try:
            return webview.evaluate(self.bootstrap)
        finally:
            webview.close()

    def finish(self):
        if self.webview:
            try:
                if self.credentials:
                    self.persist_session()
                self.webview.evaluate('window.__wuwaBackground.stopAutomation()')
                self.write_item_events()
            finally:
                self.disconnect()

    def read_credentials(self):
        """Read only at runtime. Never return configuration through logs/status/CLI."""
        try:
            value = json.loads(CONFIG.read_text(encoding='utf-8-sig'))
            if not isinstance(value, dict):
                return None
            username, password = value.get('username'), value.get('password')
            if not isinstance(username, str) or not username.strip():
                return None
            if not isinstance(password, str) or not password.strip():
                return None
            credentials = {'username': username.strip(), 'password': password}
            return self.login_credentials(credentials, value)
        except (OSError, ValueError, UnicodeError):
            return None

    def load_session(self):
        key = self.key
        if not key:
            return None
        try:
            encoded = self.state.read_runtime().get(self.session_field)
            if not encoded:
                return None
            record = json.loads(protect_session(base64.b64decode(encoded), True))
            if record.get('key') == key and record.get('cn') is self.domestic:
                return record.get('session')
        except (OSError, ValueError, RuntimeError):
            pass
        return None


    def save_session(self, session):
        key = self.key
        value = None
        if key and session:
            record = json.dumps({'key': key, 'cn': self.domestic, 'session': session}).encode()
            value = base64.b64encode(protect_session(record)).decode('ascii')
        self.state.update_runtime(**{self.session_field: value})

    def write_item_events(self):
        written = self.written_events
        events = self.webview.evaluate('window.__wuwaBackground.getItemEvents()')
        acknowledged = []
        for event in events:
            event_id = event['id']
            if event_id not in written:
                kind = event['type']
                novelty = event['novelty']
                if kind not in ('draw', 'ten2one', 'five2one') or novelty not in ('new', 'dup'):
                    raise ValueError('Invalid item event type')
                timestamp = time.strftime('%Y-%m-%d %H:%M:%S', time.localtime(event['time'] / 1000))
                detail = json.dumps(event['detail'], ensure_ascii=False, separators=(',', ':'))
                logging.getLogger('wuwatappo.items').info('%s %-3s %-8s %s', timestamp, novelty, kind, detail)
                written.add(event_id)
            acknowledged.append(event_id)
        if acknowledged:
            self.webview.evaluate('window.__wuwaBackground.ackItemEvents(' + json.dumps(acknowledged) + ')')
        written.clear()

    def command_arguments(self, command):
        args = self.args
        result = [str(Path(__file__).resolve()), command, *self.flags,
                  '--frequency', str(args.frequency), '--duration', str(args.duration)]
        for name, flag in [('enhance', '--enhance'), ('same_tier', '--same-tier'), ('auto', '--auto')]:
            if getattr(args, name):
                result.append(flag)
        if args.exe:
            result += ['--exe', str(args.exe)]
        return result

    @staticmethod
    def app_identity(executable):
        if file_version(executable) != APP_VERSION + '.0':
            raise RuntimeError(f'WuWaTappo {APP_VERSION} is required: {executable}')
        with executable.open('rb') as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as data:
            identifiers = [identifier for identifier in APP_IDS.values() if data.find(identifier.encode()) >= 0]
            if len(identifiers) == 1:
                return identifiers[0]
        raise RuntimeError(f'Cannot identify the application variant: {executable}')

    def install_candidates(self):
        folder = self.folder
        import winreg
        candidates = []
        for root in (os.environ.get('ProgramFiles', r'C:\Program Files'),
                     os.environ.get('ProgramFiles(x86)', r'C:\Program Files (x86)'),
                     str(Path(os.environ.get('LOCALAPPDATA', '')) / 'Programs')):
            candidates.append(Path(root) / folder / 'WuwaTappo.exe')
        for hive in (winreg.HKEY_CURRENT_USER, winreg.HKEY_LOCAL_MACHINE):
            try:
                with winreg.OpenKey(hive, 'Software\\kuro\\' + folder) as key:
                    for name in ('', 'InstallLocation', 'InstallDir'):
                        try:
                            value, _ = winreg.QueryValueEx(key, name)
                            if isinstance(value, str) and value:
                                path = Path(value)
                                candidates.append(path if path.suffix.lower() == '.exe' else path / 'WuwaTappo.exe')
                        except FileNotFoundError:
                            pass
            except OSError:
                pass
        return list(dict.fromkeys(candidates))

    def locate_app(self):
        value = self.args.exe
        if not value and self.args.command in ('status', 'stop'):
            saved = self.state.read_system().get('executable')
            if saved and Path(saved).is_file() and self.app_identity(Path(saved)) == self.identifier:
                value = saved
        candidates = [Path(value)] if value else self.install_candidates()
        found = []
        for path in candidates:
            if path.is_file() and path.name.lower() == 'wuwatappo.exe':
                identifier = self.app_identity(path)
                if identifier != self.identifier:
                    continue
                found.append(path.resolve())
        if not found:
            raise RuntimeError(f'No matching {self.folder} WuwaTappo.exe found; install that variant or specify its path with --exe')
        if len(found) > 1:
            raise RuntimeError('Multiple installations of the selected variant found; specify the application path with --exe')
        return found[0]

    def connection_ready(self):
        client = None
        try:
            client = self.find_main(self.args.port)
            client.evaluate(self.bootstrap)
            return True
        except (OSError, RuntimeError, ValueError):
            return False
        finally:
            if client:
                client.close()

    @contextmanager
    def temporary_debug_policy(self):
        """Restore the exact per-app registry value, even if startup fails."""
        import winreg
        with winreg.CreateKeyEx(winreg.HKEY_LOCAL_MACHINE, POLICY_KEY, 0,
                               winreg.KEY_READ | winreg.KEY_WRITE) as key:
            # Restore the registry value if an earlier startup was interrupted.
            def restore(record):
                if record['exists']:
                    winreg.SetValueEx(key, POLICY_NAME, 0, record['kind'], record['value'])
                else:
                    try:
                        winreg.DeleteValue(key, POLICY_NAME)
                    except FileNotFoundError:
                        pass
            previous = self.state.read_runtime().get('debug_policy')
            if previous:
                restore(previous)
            try:
                value, kind = winreg.QueryValueEx(key, POLICY_NAME)
                if kind not in (winreg.REG_SZ, winreg.REG_EXPAND_SZ):
                    raise RuntimeError('Unexpected existing WebView2 policy type')
                record = dict(exists=True, value=value, kind=kind)
            except FileNotFoundError:
                record = dict(exists=False, value=None, kind=None)
            self.state.update_runtime(debug_policy=record)
            try:
                flags = (f'--remote-debugging-port={self.args.port} --remote-debugging-address=127.0.0.1 '
                         '--no-proxy-server')
                winreg.SetValueEx(key, POLICY_NAME, 0, winreg.REG_SZ, flags)
                yield
            finally:
                restore(record)
                try:
                    actual = winreg.QueryValueEx(key, POLICY_NAME)
                except FileNotFoundError:
                    actual = None
                expected = (record['value'], record['kind']) if record['exists'] else None
                if actual != expected:
                    raise RuntimeError('Registry restoration verification failed')
                self.state.update_runtime(debug_policy=None)

    @staticmethod
    def terminate_app(executable):
        kernel = ctypes.WinDLL('kernel32', use_last_error=True)
        kernel.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
        kernel.OpenProcess.restype = wintypes.HANDLE
        kernel.TerminateProcess.argtypes = [wintypes.HANDLE, wintypes.UINT]
        kernel.WaitForSingleObject.argtypes = [wintypes.HANDLE, wintypes.DWORD]
        for pid in processes_for_executable(executable):
            handle = kernel.OpenProcess(0x100001, False, pid)
            if not handle:
                raise ctypes.WinError(ctypes.get_last_error())
            try:
                if not kernel.TerminateProcess(handle, 0):
                    raise ctypes.WinError(ctypes.get_last_error())
                if kernel.WaitForSingleObject(handle, 10000) != 0:
                    raise RuntimeError('WuWaTappo did not exit')
            finally:
                close_handle(handle)

    def setup_app(self):
        args = self.args
        executable = self.locate_app()
        if self.connection_ready():
            return
        ensure_port_free(args.port)
        with self.temporary_debug_policy():
            self.terminate_app(executable)
            # Give the old WebView browser time to release its user-data directory.
            time.sleep(2)
            subprocess.Popen([str(executable)], cwd=executable.parent)
            deadline = time.monotonic() + 45
            while time.monotonic() < deadline:
                if self.connection_ready():
                    return
                time.sleep(0.5)
            raise RuntimeError('WuWaTappo debug connection timed out; the temporary configuration has been restored')

    def ensure_connection(self):
        args = self.args
        executable = self.locate_app()
        args.exe = str(executable)
        if self.connection_ready() and ctypes.windll.shell32.IsUserAnAdmin():
            # The app, not Python, starts its native updater. Both must hold the
            # approved admin token or the installer could request UAC again.
            if any(not process_is_elevated(pid) for pid in processes_for_executable(executable)):
                client = self.find_main(args.port)
                try:
                    client.evaluate(QUIT_APP)
                except (OSError, RuntimeError, ValueError):
                    pass
                finally:
                    client.close()
                deadline = time.monotonic() + 10
                while processes_for_executable(executable) and time.monotonic() < deadline:
                    time.sleep(.2)
                if processes_for_executable(executable):
                    raise RuntimeError('WuWaTappo has not finished saving and exiting; an elevated restart has been deferred')
        if not self.connection_ready():
            try:
                ensure_port_free(args.port)
            except RuntimeError:
                args.port = available_port()
            print('Starting the WuWaTappo debug connection; approve the Windows administrator prompt if shown.', flush=True)
            self.setup_app()
        if not self.connection_ready():
            raise RuntimeError('Failed to establish a WuWaTappo connection')

    def stop_all(self):
        args = self.args
        executable = self.locate_app()
        active = self.state.read_system().get('executable')
        if mutex_exists(MUTEX) and active and Path(active) != executable:
            raise RuntimeError('The active worker belongs to a different installation')
        self.state.update_runtime(stop_requested=True)
        deadline = time.monotonic() + 40
        while mutex_exists(MUTEX) and time.monotonic() < deadline:
            time.sleep(0.2)
        if mutex_exists(MUTEX):
            raise RuntimeError(f'Automation is finishing the current request; retry {command_hint("stop", sys.stderr)} shortly. WuWaTappo is still open')
        client = None
        try:
            client = self.find_main(args.port)
            client.evaluate(QUIT_APP)
        except (OSError, RuntimeError, ValueError):
            pass  # Exit commonly closes CDP before sending the final response.
        finally:
            if client:
                client.close()
        deadline = time.monotonic() + 5
        while processes_for_executable(executable) and time.monotonic() < deadline:
            time.sleep(0.2)
        if processes_for_executable(executable):
            self.terminate_app(executable)
        if processes_for_executable(executable):
            raise RuntimeError('WuWaTappo has not exited yet')
        self.state.write_status(state='stopped', app_running=False, port=args.port, executable=str(executable))
        print('Automation and WuWaTappo have both stopped.')


class OSClient(Client):
    identifier = APP_IDS['global']
    folder = 'WuwaTappoGlobal'
    flags = ()
    domestic = False
    session_field = 'session_global'
    bridge = 'new OSBridge()'

    def login_credentials(self, credentials, config):
        server = config.get('server')
        if isinstance(server, str) and server.strip().lower() in GLOBAL_LOGIN_SERVERS:
            return {**credentials, 'server': server.strip().lower()}
        return None

    def server_ids(self):
        return GLOBAL_LOGIN_SERVERS[self.credentials['server']] if self.credentials else []

    def login_device_id(self):
        with self.state.status_document(write=True) as document:
            runtime = document.setdefault('_runtime', {})
            try:
                value = str(uuid.UUID(runtime.get('login_device_id', '')))
            except ValueError:
                value = str(uuid.uuid4())
            runtime['login_device_id'] = value
            return value

    def sdk_password_login(self, credentials, opener=None):
        """Official global H5 SDK email-password and authorization-code exchange.

    Credentials are sent only to the HTTPS KURO SDK endpoint. Redirects are
    refused so neither passwords nor authorization codes can change origin.
    Human verification/invalid credentials stop retries; no CAPTCHA bypass.
    """
        class NoRedirect(urllib.request.HTTPRedirectHandler):
            def redirect_request(self, req, fp, code, msg, headers, newurl):
                return None
        opener = opener or urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        # Public application identifiers from the official desktop-pet login page.
        common = dict(redirect_uri='1', __e__='1', pack_mark='1', platform='h5',
                      version='2.3.0', sdkVersion='2.3.0', deviceNum=self.login_device_id(),
                      projectId='G153', productId='A1823', client_id='7rxmydkibzzsf12om5asjnoo',
                      channelId='173', response_type='code')
        def post(endpoint, values):
            request = urllib.request.Request('https://sdkapi.kurogame-service.com/sdkcom' + endpoint,
                data=urlencode({**common, **values}).encode(), headers={
                    'Content-Type': 'application/x-www-form-urlencoded', 'Kr-Ver': '2.3.0',
                    'Accept-Language': 'en', 'Origin': 'https://sdk-prod-cdn-aws.kurogame-service.com',
                    'User-Agent': 'Mozilla/5.0'})
            with opener.open(request, timeout=12) as response:
                result = json.load(response)
            if not isinstance(result, dict) or not isinstance(result.get('code'), int):
                raise RuntimeError('Unexpected SDK response')
            if result['code'] != 0:
                raise LoginRequired(result['code'])
            data = result.get('data')
            if not isinstance(data, dict):
                raise RuntimeError('Unexpected SDK data')
            return data
        try:
            encoded = list(base64.b64encode(credentials['password'].encode('latin-1')).decode())
        except UnicodeError:
            raise LoginRequired('unsupported_password_encoding') from None
        for offset in (0, 1):
            for index in range(offset, len(encoded) - 2, 4):
                encoded[index], encoded[index + 2] = encoded[index + 2], encoded[index]
        account = post('/v2/login/emailPwd.lg', {'email': credentials['username'], 'password': ''.join(encoded)})
        if account.get('realNameUrl') or not account.get('code') or not account.get('cuid'):
            raise LoginRequired('verification_required')
        token = post('/v2/auth/getToken.lg', {'code': account['code'],
            'grant_type': 'authorization_code', 'client_secret': '32gh5r0p35ullmxrzzwk40ly'})
        if not token.get('access_token'):
            raise RuntimeError('SDK did not return a session')
        return {'access_token': token['access_token'], 'cuid': str(account['cuid']),
                'puid': str(account['id']), 'userId': str(account['sdkuserid']),
                'userName': str(account.get('username', ''))}

    def password_login(self, state):
        if not state['password_login_supported']:
            self.password_state = 'unsupported_app'
            self.password_retry = float('inf')
            return
        self.state.write_status(state='recovering_login', port=self.args.port, executable=self.args.exe,
                                password_state='authenticating', snapshot=self.webview.evaluate('window.__wuwaBackground.snapshot()'))
        try:
            sdk = self.sdk_password_login(self.credentials)
            self.password_state = 'cancelled'
            if not self.state.stop_requested() and credential_key(self.read_credentials()) == self.key:
                accepted = self.webview.evaluate('window.__wuwaBackground.beginPasswordLogin(' + json.dumps(sdk) + ')')
                self.password_state = 'restoring_role' if accepted else 'cancelled'
            self.password_retry = time.monotonic() + 60
            self.password_failures = 0
        except LoginRequired as error:
            self.password_state = ('manual_verification_required' if error.code in (41000, 71001, 'verification_required')
                                   else 'credentials_rejected')
            self.password_retry = float('inf')
        except (OSError, RuntimeError, ValueError, KeyError):
            self.password_failures += 1
            self.password_state = 'network_retry'
            self.password_retry = time.monotonic() + min(300, 30 * 2 ** min(4, self.password_failures - 1))


class CNClient(Client):
    identifier = APP_IDS['cn']
    folder = 'WuwaTappo'
    flags = ('--cn',)
    domestic = True
    session_field = 'session_cn'
    bridge = 'CNBridge.create()'

    def login_credentials(self, credentials, config):
        return credentials

    def server_ids(self):
        return []

    def password_login(self, state):
        self.password_state = 'unsupported_app'
        self.password_retry = float('inf')


class Runner:
    def __init__(self, args):
        self.args = args
        self.state = RuntimeState(STATUS)
        client_type = CNClient if args.cn else OSClient
        self.client: Client = client_type(args, self.state)

    def run(self):
        args, client = self.args, self.client
        DATA.mkdir(exist_ok=True)
        if args.command == 'status':
            print(json.dumps(client.status(), ensure_ascii=False, indent=2))
            return
        if args.command == 'check':
            print(json.dumps(client.check(), ensure_ascii=False, indent=2))
            return
        if args.command == 'start':
            self.start_background()
            return
        if not ctypes.windll.shell32.IsUserAnAdmin():
            self.elevate()
            return
        guard = acquire_mutex(MUTEX + 'Lifecycle')
        mutex = None
        try:
            # Another command may have started while acquiring the lock.
            try:
                args.port = self.state.active_port()
            except RuntimeError:
                args.port = available_port()
            if args.command == 'stop':
                client.stop_all()
                return
            if mutex_exists(MUTEX):
                raise RuntimeError(f'An automation instance is already running; run {command_hint("stop", sys.stderr)} first')
            mutex = acquire_mutex(MUTEX)
            client.ensure_connection()
        except BaseException:
            close_handle(mutex)
            raise
        finally:
            close_handle(guard)
        try:
            self.run_worker(mutex)
        finally:
            # An external stop owns shutdown when its stop marker is present.
            if not self.state.stop_requested():
                client.stop_all()

    def run_worker(self, mutex):
        args, client = self.args, self.client
        if not ctypes.windll.shell32.IsUserAnAdmin():
            raise RuntimeError(f'Use {command_hint("start", sys.stderr)} or {command_hint("run", sys.stderr)} to retain the administrator privileges required for updates')
        ItemLogHandler.configure_logging()
        executable = str(client.locate_app())
        self.state.update_runtime(stop_requested=False)
        started = time.monotonic()
        starting = True
        last_state = None
        failures = 0
        current = {}
        recovery_after = 0.0
        guard = UpdateGuard(executable)
        try:
            self.state.write_status(state='connecting', frequency=args.frequency, port=args.port, executable=executable)
            while not self.state.stop_requested():
                if args.duration and time.monotonic() - started >= args.duration:
                    break
                try:
                    client.connect()
                    before = time.monotonic()
                    client.login()
                    current = client.tick(starting)
                    failures = 0
                    login, update = current['login'], current['update']
                    guard.connected(update)
                    if update['locked'] and not guard.active and time.time() >= guard.next_attempt:
                        if client.begin_update():
                            guard.begin()
                    state = ('updating' if guard.active else
                             'recovering_login' if login['state'] == 'recovering' else
                             'waiting_login' if not login['logged_in'] else
                             'paused_account_mismatch' if login['state'] == 'account_mismatch' else
                             'waiting_update' if update['locked'] else 'running')
                    report = current.pop('report', False)
                    if report or state != last_state:
                        self.state.write_status(state=state, frequency=args.frequency, port=args.port, executable=executable,
                                                password_state=client.password_state, snapshot=current, persist=report)
                        last_state = state
                        if report:
                            starting = False
                    client.write_item_events()
                    wait_until = before + 1.0 / args.frequency
                    while not self.state.stop_requested() and time.monotonic() < wait_until:
                        time.sleep(min(0.1, max(0, wait_until - time.monotonic())))
                except (OSError, ValueError, RuntimeError) as exc:
                    client.disconnect()
                    last_state = None
                    failures += 1
                    error = {'connection': type(exc).__name__, 'retry': failures}
                    self.state.write_status(state='waiting_connection', port=args.port, executable=executable,
                                            error=error, snapshot=current)
                    waiting = guard.waiting()
                    if waiting:
                        self.state.write_status(state=waiting, port=args.port, executable=executable)
                    elif time.monotonic() >= recovery_after and failures >= 2:
                        recovery_after = time.monotonic() + 60
                        try:
                            client.ensure_connection()
                        except (OSError, RuntimeError, ValueError) as recovery_error:
                            error['restart'] = type(recovery_error).__name__
                            self.state.write_status(state='waiting_connection', port=args.port, executable=executable,
                                                    error=error, snapshot=current)
                    for _ in range(min(300, 20 * failures)):
                        if self.state.stop_requested():
                            break
                        time.sleep(0.1)
        except KeyboardInterrupt:
            pass
        finally:
            try:
                client.finish()
            except (OSError, RuntimeError, ValueError):
                pass
            try:
                self.state.write_status(state='stopped', port=args.port, executable=executable, snapshot=current)
            finally:
                close_handle(mutex)

    def start_background(self):
        args, client = self.args, self.client
        if mutex_exists(MUTEX):
            print(f'Automation is already running; run {command_hint("stop")} before restarting with different options.')
            return
        if client.is_running():
            command = ' '.join(('python wuwatappo_auto.py stop', *client.flags))
            if args.exe:
                command += ' --exe ' + subprocess.list2cmdline([str(args.exe)])
            print(f'WuWaTappo is already running; run {command_hint(command)} before {command_hint("start")}.')
            return
        if not ctypes.windll.shell32.IsUserAnAdmin():
            self.elevate()
            return
        pythonw = Path(sys.executable).with_name('pythonw.exe')
        executable = str(pythonw if pythonw.exists() else Path(sys.executable))
        child = subprocess.Popen([executable, *client.command_arguments('run')], cwd=ROOT,
                                 stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                 stderr=subprocess.DEVNULL,
                                 creationflags=subprocess.CREATE_NO_WINDOW | subprocess.DETACHED_PROCESS)
        deadline = time.monotonic() + 70
        while time.monotonic() < deadline:
            if child.poll() is not None:
                raise RuntimeError(f'Background startup failed (exit code {child.returncode}); run {command_hint("status", sys.stderr)} for details')
            status = self.state.read_system()
            if status.get('pid') == child.pid and status.get('state') in (
                    'running', 'waiting_login', 'recovering_login', 'waiting_update',
                    'updating', 'restarting_after_update', 'update_needs_attention', 'paused_account_mismatch'):
                print(f'Background automation started: PID {child.pid}, state {status["state"]}.')
                return
            time.sleep(0.2)
        raise RuntimeError(f'Background automation is not ready yet; run {command_hint("status", sys.stderr)} to check it. No duplicate process will be created')

    def elevate(self):
        """Re-run the same documented command with the approved admin token."""
        args = self.args
        command = self.client.command_arguments(args.command)
        class ShellInfo(ctypes.Structure):
            _fields_ = [('cbSize', wintypes.DWORD), ('fMask', wintypes.ULONG),
                        ('hwnd', wintypes.HWND), ('lpVerb', wintypes.LPCWSTR),
                        ('lpFile', wintypes.LPCWSTR), ('lpParameters', wintypes.LPCWSTR),
                        ('lpDirectory', wintypes.LPCWSTR), ('nShow', ctypes.c_int),
                        ('hInstApp', wintypes.HINSTANCE), ('lpIDList', ctypes.c_void_p),
                        ('lpClass', wintypes.LPCWSTR), ('hkeyClass', wintypes.HKEY),
                        ('dwHotKey', wintypes.DWORD), ('hIcon', wintypes.HANDLE),
                        ('hProcess', wintypes.HANDLE)]
        info = ShellInfo(); info.cbSize = ctypes.sizeof(info); info.fMask = 0x40
        info.lpVerb = 'runas'; info.lpFile = sys.executable
        info.lpParameters = subprocess.list2cmdline(command)
        info.lpDirectory = str(ROOT); info.nShow = 1 if args.command == 'run' else 0
        shell = ctypes.WinDLL('shell32', use_last_error=True)
        shell.ShellExecuteExW.argtypes = [ctypes.POINTER(ShellInfo)]
        if not shell.ShellExecuteExW(ctypes.byref(info)):
            raise ctypes.WinError(ctypes.get_last_error())
        kernel = ctypes.WinDLL('kernel32', use_last_error=True)
        kernel.WaitForSingleObject.argtypes = [wintypes.HANDLE, wintypes.DWORD]
        kernel.GetExitCodeProcess.argtypes = [wintypes.HANDLE, ctypes.POINTER(wintypes.DWORD)]
        try:
            while kernel.WaitForSingleObject(info.hProcess, 200) == 258:
                pass
            code = wintypes.DWORD()
            if not kernel.GetExitCodeProcess(info.hProcess, ctypes.byref(code)) or code.value:
                raise RuntimeError(f'The administrator command did not complete; run {command_hint("status", sys.stderr)} for details')
            print(f'Command completed; run {command_hint("status")} to check the current state.')
        finally:
            close_handle(info.hProcess)

    @staticmethod
    def argument_parser():
        parser = argparse.ArgumentParser(
            description='WuWaTappo background clicking and automatic chest opening.',
            formatter_class=argparse.RawDescriptionHelpFormatter,
            epilog="""Commands:
  start   Start in the background (default); request stop first if WuWaTappo is running
  run     Run in the foreground; Ctrl+C stops automation and closes WuWaTappo
  stop    Stop automation and close WuWaTappo
  status  Show the current state and automatically assigned port
  check   Check the existing connection without clicking, opening chests, or synthesizing

Examples:
  python wuwatappo_auto.py start -a
  python wuwatappo_auto.py start -e
  python wuwatappo_auto.py start -s
  python wuwatappo_auto.py start --cn -e
  python wuwatappo_auto.py stop

Defaults: Global variant, automatic chest opening, continuous operation.
Synthesis preserves one copy of each item; -e, -s, and -a are mutually exclusive.
-a checks collection progress by type and tier: upgrade while higher tiers are incomplete;
use same-tier synthesis when all higher tiers are complete and the current tier is incomplete.
After a successful draw, perform at most one synthesis every 30 seconds.
Auto-login is enabled when config.json beside this script contains username/password.""")
        parser.add_argument('command', choices=['start', 'run', 'stop', 'status', 'check'],
                            nargs='?', default='start', help='command to execute (default: start)')
        parser.add_argument('--cn', action='store_true', help='CN switch: True when specified, False otherwise (Global). \033[1;31mNote: the CN variant has not been tested\033[0m')
        synthesis = parser.add_mutually_exclusive_group()
        synthesis.add_argument('-e', '--enhance', action='store_true', help='upgrade only: combine 10 items of the same type and rarity into 1; mutually exclusive with -s and -a')
        synthesis.add_argument('-s', '--same-tier', action='store_true', help='same-tier only: combine 5 items of the same type and rarity into 1; mutually exclusive with -e and -a')
        synthesis.add_argument('-a', '--auto', action='store_true', help='choose upgrade or same-tier synthesis based on collection progress; mutually exclusive with -e and -s')
        parser.add_argument('-f', '--frequency', type=float, default=5, help='clicks per second (default: 5; range: 0.2-20)')
        parser.add_argument('-d', '--duration', type=float, default=0, help='duration in seconds; 0 runs continuously (default)')
        parser.add_argument('-x', '--exe', help='full path to WuwaTappo.exe; detected automatically by default')
        return parser

    @classmethod
    def main(cls):
        parser = cls.argument_parser()
        args = parser.parse_args()
        if not 0.2 <= args.frequency <= 20 or not math.isfinite(args.duration) or args.duration < 0:
            parser.error('Invalid frequency or duration')
        if os.name != 'nt':
            parser.error('Windows is required')
        cls(args).run()


if __name__ == '__main__':
    try:
        Runner.main()
    except (OSError, RuntimeError, ValueError) as error:
        if sys.stderr:
            print(f'Startup/connection failed: {error}', file=sys.stderr)
        sys.exit(1)
