"use strict";
const el = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const cap = s => s[0].toUpperCase()+s.slice(1);
const tag = v => '<span class="tag '+esc(v)+'"><i></i>'+esc(cap(v))+'</span>';
const link = (url, text) => '<a href="'+esc(url)+'">'+esc(text)+'</a>';
const base = "https://github.com/IMNOTAKAU/fat-atlas";
const params = new URLSearchParams(location.search);
const query = el('query'), category = el('category');
let data = [], status = params.get("status") || "";
function illustration(){
  let s='<g fill="none" stroke="#48846a" stroke-width=".68">';
  for(let k=0;k<44;k++){
    const a=k*0.078;
    s+='<path opacity=".68" d="';
    for(let j=0;j<=200;j++){
      const t=j*Math.PI/100, r=1+.13*Math.sin(3*t+a)+.06*Math.cos(5*t-a);
      const x=206+(142-1.84*k)*r*Math.cos(t)+k*.86;
      const y=107+(76-1.1*k)*r*Math.sin(t)-.19*(x-206);
      s+=(j?'L':'M')+x.toFixed(1)+' '+y.toFixed(1);
    }
    s+='Z"/>';
  }
  s+='</g>';
  for(let j=1;j<270;j++){
    const t=j*2.399963, r=Math.sqrt(j/270);
    s+='<circle cx="'+(241+46*r*Math.cos(t))+'" cy="'+(98+23*r*Math.sin(t)-8*r*Math.cos(t))+'" r="'+(1.8-.9*r)+'" fill="#246851"/>';
  }
  el('art').innerHTML=s;
}
function meta(f) {
  return '<div class="meta"><b>'+esc(f.topic)+'</b> · '+esc(f.repo.split('/')[0])+' · '+f.claims.length+' claims · Lean checked</div>';
}
function list(){
  const q=query.value.trim().toLowerCase();
  const rows=data.filter(f=>(!category.value||f.topic===category.value)&&(!status||status===f.verdict)&&f.search.includes(q));
  const filters=new URLSearchParams();
  if(q) filters.set('q',query.value);
  if(status) filters.set('status',status);
  if(category.value)filters.set('topic',category.value);
  history.replaceState(null,'',location.pathname+(filters.size?'?'+filters:''));
  el('count').textContent=rows.length+' findings · '+rows.reduce((n,f)=>n+f.claims.length,0)+' claims';
  el('pills').innerHTML=['','supported','contradicted','inconclusive'].map(v=>'<button data-value="'+v+'" class="'+(status===v?'on':'')+'">'+(v?cap(v):'All')+'</button>').join('');
  el('results').innerHTML=rows.map(f=>{
    const match=q && f.claims.find(c=>(c.id+' '+c.statement).toLowerCase().includes(q));
    const url='?id='+f.id+(match?'&claim='+encodeURIComponent(match.id):'');
    return '<a class="row" href="'+url+'"><div>'+tag(f.verdict)+'<span class="ref">'+f.id+'</span></div><div><h2>'+esc(f.title)+'</h2><p>'+esc(f.summary)+'</p>'+meta(f)+'</div><span class="arrow">↗</span></a>';
  }).join('')||'<div class="empty">No findings match. <button id="clear">Clear filters</button></div>';
  if(el('clear')) el('clear').onclick=()=>{query.value=category.value=status='';list()};
}
function detail(f){
  el('intro').hidden=el('catalog').hidden=true;
  const page=el('detail');page.hidden=false;
  if(!f){page.innerHTML=link('./','Unknown finding · See all findings');return}
  document.title=f.id+' · '+f.title;
  const src='https://github.com/'+f.repo+'/blob/'+f.revision+'/';
  const cmd='fat reproduce '+f.id+' --lean';
  const proof='files/'+f.id;
  const evidence=(links,title)=>'<div><b>'+links.length+' '+title+'</b>'+(links.length?links.map((s,i)=>link(s,'Evidence '+(i+1))).join(' · '):'No independent evidence recorded')+'</div>';
  const target=params.get('claim')||f.focus;
  const claims=[...f.claims].sort((a,b)=>Number(b.id===f.focus)-Number(a.id===f.focus));
  const url='?id='+f.id+'&claim=';
  const next=data.filter(d=>d.previous===f.id);
  page.innerHTML=link('./','← All findings')+'<div class="heading"><span class="eyebrow">'+f.id+' / '+esc(f.topic)+'</span>'+tag(f.verdict)+'</div><h1>'+esc(f.title)+'</h1><p>'+esc(f.summary)+'</p>'+
    '<div class="meta">'+link(src+f.study,f.repo)+' · '+esc(f.revision.slice(0,9))+' · Fat '+esc(f.fat)+'</div>'+
    '<div class="links">'+link(src+f.study,'Study ↗')+link(src+'README.md','Raw replay guide ↗')+link(proof+'.json','Report')+link(proof+'.lean','Lean certificate')+link(base+'/issues/new?title='+encodeURIComponent('Challenge '+f.id),'Challenge ↗')+(f.previous?link('?id='+f.previous,'Previous record'):'')+next.map(n=>link('?id='+n.id,'Follow-up '+n.id)).join('')+'</div>'+
    '<div class="checks"><div><b>Lean checked</b>Decision rules and dependencies</div>'+evidence(f.reproductions,'reproductions')+evidence(f.replications,'replications')+'</div>'+
    '<div class="code"><code>'+cmd+'</code><button id="copy">Copy</button></div><div class="sub">Checks the published inputs and report. For a snapshot, recompute the underlying measurements separately. '+link('https://github.com/IMNOTAKAU/fat','Install Fat')+'</div>'+
    '<div class="heading"><h2>Claims ('+claims.length+')</h2><small>Primary claim first</small></div>'+
    claims.map(c=>'<details id="'+esc(c.id)+'" '+(target===c.id?'open':'')+'><summary>'+tag(c.verdict)+'<span>'+esc(c.statement)+'</span></summary><div class="meta">'+link(url+c.id,c.id)+(c.dependencies.length?' · Depends on '+c.dependencies.map(d=>link(url+d,d)).join(', '):'')+'</div><pre>'+esc(JSON.stringify({rule:c.rule,metrics:c.metrics},null,2))+'</pre></details>').join('');
  el('copy').onclick=async()=>{try{await navigator.clipboard.writeText(cmd);el('copy').textContent='Copied'}catch{el('copy').textContent='Select command'}};
  if(params.has('claim'))document.querySelector('details[open]')?.scrollIntoView();
}
async function start(){
  const res=await fetch('index.json');
  if(!res.ok)throw Error('index');
  data=(await res.json()).reverse();
  if(params.has('id'))return detail(data.find(f=>f.id===params.get('id')));
  illustration();
  data.forEach(f=>f.search=[f.id,f.title,f.summary,f.repo,f.topic,...f.claims.flatMap(c=>[c.id,c.statement])].join(' ').toLowerCase());
  for(const topic of new Set(data.map(r=>r.topic)))category.add(new Option(topic,topic));
  if(params.has('topic'))category.value=params.get('topic');
  query.value=params.get('q')||'';
  if(innerWidth<600)query.placeholder='Search claims or IDs';
  query.oninput=category.onchange=list;
  el('pills').onclick=e=>{if(e.target.tagName==='BUTTON'){status=e.target.dataset.value;list()}};
  list();
}
start().catch(()=>{el('results').textContent='Could not open the registry. Reload or download the index.'});
