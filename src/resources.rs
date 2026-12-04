//! Built-in resources for the ad blocker:
//! - "redirect" stand-ins: harmless replacements for blocked ad libraries, so pages that check
//!   whether ads loaded don't notice the blocker;
//! - scriptlets (res/scriptlets.js) that filter lists use to defuse anti-adblock scripts.

use adblock::resources::{MimeType, Resource, ResourceType};
use base64::Engine as _;
use base64::engine::general_purpose::STANDARD;

const SCRIPTLETS: &str = include_str!("../res/scriptlets.js");

const FINGERPRINT2: &str = r#"(function(){'use strict';
let id='';for(let i=0;i<8;i++)id+=(Math.random()*0x10000+0x1000|0).toString(16).slice(-4);
const fp2=function(){};
fp2.get=function(opts,cb){if(!cb)cb=opts;setTimeout(function(){if(typeof cb==='function')cb(id,[]);},1);};
fp2.prototype={get:fp2.get};
window.Fingerprint2=fp2;})();"#;

const FINGERPRINT3: &str = r#"(function(){'use strict';
let id='';for(let i=0;i<8;i++)id+=(Math.random()*0x10000+0x1000|0).toString(16).slice(-4);
const FingerprintJS=class{static hashComponents(){return id;}static load(){return Promise.resolve(new FingerprintJS());}get(){return Promise.resolve({visitorId:id});}};
window.FingerprintJS=FingerprintJS;})();"#;

const GIF_1X1: &str = "R0lGODlhAQABAIAAAAAAAP///yH5BAEAAAAALAAAAAABAAEAAAIBRAA7";

const GPT: &str = r#"(function(){'use strict';
const noop=function(){},self_=function(){return this;},nul=function(){return null;},arr=function(){return [];},str=function(){return '';};
const Slot=function(){};let p=Slot.prototype;
for(const k of ['addService','clearCategoryExclusions','clearTargeting','defineSizeMapping','set','setCategoryExclusion','setClickUrl','setCollapseEmptyDiv','setTargeting','updateTargetingFromMap','getSlotId'])p[k]=self_;
for(const k of ['getAdUnitPath','getAttributeKeys','getCategoryExclusions','getTargeting','getTargetingKeys'])p[k]=arr;
p.get=nul;p.getResponseInformation=nul;p.getDomId=str;p.getSlotElementId=str;
p.setConfig=self_;p.setForceSafeFrame=self_;p.setSafeFrameConfig=self_;p.getConfig=function(){return {};};p.getSizes=arr;p.getHtml=str;p.getEscapedQemQueryId=str;
const Passback=function(){};p=Passback.prototype;p.display=noop;p.get=nul;
for(const k of ['set','setClickUrl','setTagForChildDirectedTreatment','setTargeting','updateTargetingFromMap'])p[k]=self_;
const SizeMap=function(){};SizeMap.prototype.addSize=self_;SizeMap.prototype.build=nul;
const pubads={get:nul,getSlots:arr,getTargeting:arr,getTargetingKeys:arr,getAttributeKeys:arr,isInitialLoadDisabled:function(){return false;},getSlotIdMap:function(){return {};},
 definePassback:function(){return new Passback();},defineOutOfPagePassback:function(){return new Passback();}};
for(const k of ['addEventListener','clearCategoryExclusions','clearTagForChildDirectedTreatment','clearTargeting','set','setCategoryExclusion','setCookieOptions','setForceSafeFrame','setLocation','setPublisherProvidedId','setPrivacySettings','setRequestNonPersonalizedAds','setSafeFrameConfig','setTagForChildDirectedTreatment','setTargeting','setVideoContent'])pubads[k]=self_;
for(const k of ['clear','collapseEmptyDivs','disableInitialLoad','display','enableAsyncRendering','enableLazyLoad','enableSingleRequest','enableSyncRendering','enableVideoAds','refresh','removeEventListener','setCentering','updateCorrelator'])pubads[k]=noop;
const gt=window.googletag||{};const queued=Array.isArray(gt.cmd)?gt.cmd.slice():[];
gt.apiReady=true;gt.pubadsReady=true;gt.cmd=[];gt.cmd.push=function(f){try{f();}catch(e){}return 1;};
gt.pubads=function(){return pubads;};gt.companionAds=function(){return {addEventListener:self_,enableSyncLoading:noop,setRefreshUnfilledSlots:noop};};
gt.content=function(){return {addEventListener:self_,setContent:noop};};
gt.defineSlot=function(){return new Slot();};gt.defineOutOfPageSlot=function(){return new Slot();};
gt.sizeMapping=function(){return new SizeMap();};gt.destroySlots=noop;gt.disablePublisherConsole=noop;gt.display=noop;gt.enableServices=noop;gt.getVersion=str;gt.setAdIframeTitle=noop;
gt.setConfig=noop;gt.getConfig=function(){return {};};gt.openConsole=noop;
gt.enums={OutOfPageFormat:{REWARDED:4,TOP_ANCHOR:2,BOTTOM_ANCHOR:3,INTERSTITIAL:5,LEFT_SIDE_RAIL:6,RIGHT_SIDE_RAIL:7},TrafficSource:{ORGANIC:0,PURCHASED:1}};
window.googletag=gt;for(const f of queued)gt.cmd.push(f);
})();"#;

const ADSBYGOOGLE: &str = r#"(function(){'use strict';
window.adsbygoogle={loaded:true,push:function(){}};
const mark=function(){for(const el of document.querySelectorAll('ins.adsbygoogle')){el.setAttribute('data-adsbygoogle-status','done');el.setAttribute('data-ad-status','filled');}};
if(document.readyState==='loading')document.addEventListener('DOMContentLoaded',mark,{once:true});else mark();
})();"#;

const ANALYTICS: &str = r#"(function(){'use strict';
const noop=function(){};const Tracker=function(){};Tracker.prototype.get=noop;Tracker.prototype.set=noop;Tracker.prototype.send=noop;
const w=window;const name=w.GoogleAnalyticsObject||'ga';const prev=w[name];
const ga=function(){const a=Array.from(arguments);if(!a.length)return;const last=a[a.length-1];let cb=null;
 if(last instanceof Object&&typeof last.hitCallback==='function')cb=last.hitCallback;else if(typeof last==='function')cb=function(){last(ga.create());};
 else{const i=a.indexOf('hitCallback');if(i!==-1&&typeof a[i+1]==='function')cb=a[i+1];}
 if(cb){try{cb();}catch(e){}}};
ga.create=function(){return new Tracker();};ga.getByName=function(){return new Tracker();};ga.getAll=function(){return [new Tracker()];};ga.remove=noop;ga.loaded=true;w[name]=ga;
const dl=w.dataLayer;if(dl instanceof Object){if(dl.hide instanceof Object&&typeof dl.hide.end==='function'){dl.hide.end();dl.hide.end=noop;}
 const run=function(it){if(it instanceof Object&&typeof it.eventCallback==='function'){setTimeout(it.eventCallback,1);it.eventCallback=noop;}};
 if(typeof dl.push==='function'){dl.push=new Proxy(dl.push,{apply(t,s,args){run(args[0]);return Reflect.apply(t,s,args);}});}
 if(Array.isArray(dl))dl.slice().forEach(run);}
if(typeof prev==='function'&&Array.isArray(prev.q)){const q=prev.q.slice();prev.q.length=0;for(const e of q)ga(...e);}
})();"#;

const GA_LEGACY: &str = r#"(function(){'use strict';const noop=function(){};
const t={_addIgnoredOrganic:noop,_addIgnoredRef:noop,_addItem:noop,_addOrganic:noop,_addTrans:noop,_clearIgnoredOrganic:noop,_clearIgnoredRef:noop,_clearOrganic:noop,_cookiePathCopy:noop,_deleteCustomVar:noop,_getName:noop,_setAccount:noop,_getAccount:noop,_getClientInfo:noop,_getDetectFlash:noop,_getDetectTitle:noop,_getLinkerUrl:function(a){return a;},_getLocalGifPath:noop,_getServiceMode:noop,_getVersion:noop,_getVisitorCustomVar:noop,_initData:noop,_link:noop,_linkByPost:noop,_setAllowAnchor:noop,_setAllowHash:noop,_setAllowLinker:noop,_setCampaignTrack:noop,_setCookiePath:noop,_setCustomVar:noop,_setDomainName:noop,_setSampleRate:noop,_setSessionCookieTimeout:noop,_setSiteSpeedSampleRate:noop,_setVar:noop,_setVisitorCookieTimeout:noop,_trackEvent:noop,_trackPageLoadTime:noop,_trackPageview:noop,_trackSocial:noop,_trackTiming:noop,_trackTrans:noop,_visitCode:noop};
const gat={_anonymizeIP:noop,_createTracker:function(){return t;},_forceSSL:noop,_getPlugin:noop,_getTracker:function(){return t;},_getTrackerByName:function(){return t;},_getTrackers:noop};
window._gat=gat;const q=window._gaq||[];if(Array.isArray(q)){const fns=q.slice().filter(function(e){return typeof e==='function';});window._gaq={push:function(e){if(typeof e==='function')try{e();}catch(x){}}};fns.forEach(function(f){try{f();}catch(x){}});}
})();"#;

const APSTAG: &str = r#"(function(){'use strict';const noop=function(){};
const old=window.apstag;const queued=old&&Array.isArray(old._Q)?old._Q.slice():[];
const ap={_Q:[],fetchBids:function(a,b){if(typeof b==='function')b([]);},init:noop,setDisplayBids:noop,targetingKeys:function(){return [];}};
ap._Q.push=function(e){try{if(e&&e[0]==='f')ap.fetchBids.apply(null,e[1]);}catch(x){}return 0;};
window.apstag=ap;for(const e of queued)ap._Q.push(e);})();"#;

const BAB: &str = r#"(function(){'use strict';
const Fab=function(){};const p=Fab.prototype;
p.check=function(){return this;};p.clearEvent=function(){};p.emitEvent=function(){};p.setOption=function(){return this;};
p.on=function(detected,fn){if(!detected&&typeof fn==='function')setTimeout(fn,1);return this;};
p.onDetected=function(){return this;};p.onNotDetected=function(fn){if(typeof fn==='function')setTimeout(fn,1);return this;};
p.options={set:function(){return this;},get:function(){return this;}};
const inst=new Fab();
for(const n of ['BlockAdBlock','FuckAdBlock','SniffAdBlock'])try{Object.defineProperty(window,n,{get:function(){return Fab;},set:function(){},configurable:false});}catch(e){}
for(const n of ['blockAdBlock','fuckAdBlock','sniffAdBlock'])try{Object.defineProperty(window,n,{get:function(){return inst;},set:function(){},configurable:false});}catch(e){}
})();"#;

const POPADS: &str = r#"(function(){'use strict';
const magic=String.fromCharCode(Date.now()%26+97)+Math.floor(Math.random()*982451653+982451653).toString(36);
const prev=window.onerror;window.onerror=function(msg){if(typeof msg==='string'&&msg.indexOf(magic)!==-1)return true;if(typeof prev==='function')return prev.apply(this,arguments);};
const boom=function(){throw new Error(magic);};
for(const n of ['PopAds','popns'])try{Object.defineProperty(window,n,{get:boom,set:boom});}catch(e){}
})();"#;

fn res(name: &str, aliases: &[&str], mime: &str, content_b64: String) -> Resource {
    Resource {
        name: name.to_string(),
        aliases: aliases.iter().map(|s| s.to_string()).collect(),
        kind: ResourceType::Mime(MimeType::from(mime)),
        content: content_b64,
        dependencies: Vec::new(),
        permission: Default::default(),
    }
}

fn text(name: &str, aliases: &[&str], mime: &str, body: &str) -> Resource {
    res(name, aliases, mime, STANDARD.encode(body))
}

pub fn all() -> Vec<Resource> {
    let js = "application/javascript";
    let mut out = vec![
        text("noop.js", &["noopjs", "abp-resource:blank-js"], js, "(function(){'use strict';})();"),
        text("noop.txt", &["nooptext", "empty"], "text/plain", ""),
        text("noop.css", &["noopcss", "abp-resource:blank-css"], "text/css", ""),
        text("noop.html", &["noopframe", "abp-resource:blank-html"], "text/html", "<!DOCTYPE html><html><head></head><body></body></html>"),
        text("noop.json", &["noopjson"], "application/json", "{}"),
        text("noop-vmap1.0.xml", &["noopvmap-1.0", "noop-vmap1.xml"], "text/xml",
            "<?xml version=\"1.0\" encoding=\"UTF-8\"?><vmap:VMAP xmlns:vmap=\"http://www.iab.net/videosuite/vmap\" version=\"1.0\"></vmap:VMAP>"),
        res("1x1.gif", &["1x1-transparent.gif", "abp-resource:1x1-transparent-gif"], "image/gif", GIF_1X1.into()),
        res("2x2.png", &["2x2-transparent.png", "3x2.png", "3x2-transparent.png", "32x32.png", "32x32-transparent.png"], "image/gif", GIF_1X1.into()),
        text("googletagservices_gpt.js", &["googletagservices.com/gpt.js", "googletagservices-gpt"], js, GPT),
        text("googlesyndication_adsbygoogle.js", &["googlesyndication.com/adsbygoogle.js", "googlesyndication-adsbygoogle"], js, ADSBYGOOGLE),
        text("google-analytics_analytics.js", &["google-analytics.com/analytics.js", "googletagmanager_gtm.js", "googletagmanager.com/gtm.js", "google-analytics-analytics"], js, ANALYTICS),
        text("google-analytics_ga.js", &["google-analytics.com/ga.js", "google-analytics-ga"], js, GA_LEGACY),
        text("amazon_apstag.js", &["amazon-adsystem.com/aax2/amzn_ads.js", "amazon-apstag"], js, APSTAG),
        text("doubleclick_instream_ad_status.js", &["doubleclick.net/instream/ad_status.js"], js, "window.google_ad_status=1;"),
        text("nobab.js", &["bab-defuser.js", "nobab2.js", "nofab.js", "fuckadblock.js-3.2.0", "blockadblock.js"], js, BAB),
        text("popads.js", &["popads.net.js", "prevent-popads-net.js"], js, POPADS),
        text("prebid-ads.js", &[], js, "window.canRunAds=true;window.isAdBlockActive=false;"),
        text("scorecardresearch_beacon.js", &["scorecardresearch.com/beacon.js"], js, "window.COMSCORE={purge:function(){window._comscore=[];},beacon:function(){}};"),
        // As uBlock's: a random id per page instead of a fingerprint.
        text("fingerprint2.js", &[], js, FINGERPRINT2),
        text("fingerprint3.js", &[], js, FINGERPRINT3),
        text("chartbeat.js", &[], js, "(function(){'use strict';const noop=function(){};window.pSUPERFLY={activity:noop,virtualPage:noop};})();"),
    ];
    // Scriptlets: one function per `// @resource name aliases...` block.
    let mut blocks: Vec<(Vec<String>, String)> = Vec::new();
    for line in SCRIPTLETS.lines() {
        if let Some(header) = line.strip_prefix("// @resource ") {
            blocks.push((header.split_whitespace().map(String::from).collect(), String::new()));
        } else if let Some((_, body)) = blocks.last_mut() {
            body.push_str(line);
            body.push('\n');
        }
    }
    for (names, body) in blocks {
        if names.is_empty() {
            continue;
        }
        let aliases: Vec<&str> = names[1..].iter().map(|s| s.as_str()).collect();
        // "application/javascript": the engine only injects that (or templates); a resource
        // that starts with a function is called with the filter's arguments.
        out.push(text(&names[0], &aliases, "application/javascript", body.trim()));
    }
    out
}
