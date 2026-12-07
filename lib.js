let TS=1; /* time/effort multiplier: 1 while the player waits, larger for background generation */
const pick=a=>a[Math.random()*a.length|0];
const sh=a=>{for(let i=a.length;i>1;){const j=Math.random()*i--|0;[a[i],a[j]]=[a[j],a[i]]}return a};
let CUR;const HX=[[0,1],[1,0],[1,-1],[0,-1],[-1,0],[-1,1]],dirs=()=>CUR.hex?HX:D8;
const at=(n,i,dr,dc)=>{if(CUR.hex){const j=CUR.idx.get((CUR.q[i]+dc+40)*100+CUR.r[i]+dr+40);return j==null?-1:j}const y=(i/n|0)+dr,x=i%n+dc;return y>=0&&y<n&&x>=0&&x<n?y*n+x:-1};
const D8=[[0,1],[1,0],[0,-1],[-1,0],[1,1],[1,-1],[-1,1],[-1,-1]],KN=[[1,2],[2,1],[-1,2],[-2,1],[1,-2],[2,-1],[-1,-2],[-2,-1]];
const OFF={t4:D8.slice(0,4),d2:D8.slice(0,4).map(d=>d.map(x=>2*x)),kn:KN};const HX2=HX.map(d=>d.map(x=>2*x)),offs=o=>CUR.hex?(o=='d2'?HX2:HX):OFF[o];
const D4=D8.slice(0,4),nb=(n,i,k,o=CUR.hex?HX:k==4?D4:k==8?D8:D8.slice(0,k))=>{const c=CUR._nb||(CUR._nb=new Map);let t=c.get(o);if(!t)c.set(o,t=[]);return t[i]||(t[i]=o.map(d=>at(n,i,...d)).filter(j=>j>=0))};
const ec=(P,key)=>{const l=P.L[+key.slice(1)];return key[0]=='a'?l:l.slice().reverse()};
const endp=(P,l,e)=>{const g=P.L[l],d=P.Ld[l],[x,y]=P.px[e=='a'?g[0]:g[g.length-1]],s=(e=='a'?-1:1)*(P.hex?.78:1);return[x+s*d[0],y+s*d[1],P.hex?2:0]};
const dup=(G,a,b)=>{for(const g of G){const s={};for(const i of g){const v=a[i];if(v==null)continue;if(v in s){b(i);b(s[v])}s[v]=i}}};
const bnd=(P,r,a,b,G)=>{for(const k in r.c){const g=G[k],t=r.c[k];let s=0,u=0;for(const i of g)a[i]==null?u++:s+=a[i];if(s+u*P.lo>t||s+u*P.hi<t){b(k);g.forEach(i=>a[i]!=null&&b(i))}}};
const conn=(P,a,t,b)=>{const sn=Array(P.N).fill(0),cs=[];for(let s=0;s<P.N;s++){if(sn[s]||a[s]!=null&&a[s]!==t)continue;const st=[s],ts=[];sn[s]=1;while(st.length){const i=st.pop();if(a[i]===t)ts.push(i);for(const j of nb(P.n,i,4))if(!sn[j]&&(a[j]==null||a[j]===t)){sn[j]=1;st.push(j)}}if(ts.length)cs.push(ts)}
 if(cs.length>1){cs.sort((x,y)=>y.length-x.length);cs.slice(1).forEach(c=>c.forEach(i=>b(i)))}};
const grp=(P,r)=>P.m=='e'?P.LE:r.p=='R'?P.G:P.L;
const SUMF={gen:(P,r,s)=>{const o={};grp(P,r).forEach((g,k)=>o[k]=g.reduce((x,i)=>x+s[i],0));return o},
 chk:(P,r,a,b)=>bnd(P,r,a,b,grp(P,r)),
 pos:(P,r,k)=>{if(r.p=='R'){const[x,y]=P.px[P.G[k][0]];return[x-.25,y-.22,1]}return endp(P,+k,'b')}};
const gc=n=>CUR.hex||n==4?'an edge':'an edge or a corner';
/* ============================================================================
   RULES
   Every rule R[t] has
     m    puzzle kind(s): 'n' numbers in cells | 'c' cells light/dark | 'e' edges on/off
     d    text shown to the player
     gen  (P,rule,solution) -> clues derived from a solution (keys = cells, lines, ...)
     chk  (P,rule,assignment,flag) -> calls flag(x) for everything that breaks the rule;
          the assignment may be partial (null = unknown), so only certain violations are flagged
     pos  where a clue is drawn   fix: clues that can never be hidden
   ========================================================================== */
const uf=(P,a,pr,o)=>{const p=[...Array(P.N0+1).keys()],f=x=>p[x]==x?x:p[x]=f(p[x]);P.sep.forEach((s,e)=>{if((o||s[0]<P.N0&&s[1]<P.N0)&&!(P.blk&&(P.blk[s[0]]||P.blk[s[1]]))&&pr(a[e]))p[f(s[0])]=f(s[1])});return f};
/* a wall edge ends abruptly when, at one of its corners, every other edge is known to be open */
const deadEnd=(P,a,e)=>P.ep[e].some(c=>P.cor[c].every(x=>x==e||a[x]===0));
/* shared by all 'edges split the grid into regions' rules: returns L (regions as far as known to be joined) and U (regions as large as they could still become).
   The border is always a wall. A region is a set of cells joined without crossing a wall; walls may also run inside a region, except when noIn is set (rectangles):
   then a wall with the same region on both sides is always counted as an error (the solver relies on it)
   but it is only shown in red once the line really dead-ends ('~' keys are counted but never drawn). */
const rgn=(P,a,b,noIn)=>{const L=uf(P,a,v=>v===0),U=uf(P,a,v=>v!==1);P.sep.forEach((s,e)=>{if(s[1]==P.N0){if(a[e]===0)b(e)}else if(noIn&&a[e]===1&&L(s[0])==L(s[1]))b(deadEnd(P,a,e)?e:'~'+e)});return[L,U]};
/* edge midpoints, to find the mirror image of an edge */
const mkey=p=>Math.round(p[0]*20)+','+Math.round(p[1]*20),mmap=P=>P._mm||(P._mm=new Map(P.mid.map((p,e)=>[mkey(p),e])));
const sszBad=(P,a,i)=>{const v=a[i],N=P.N,mk=P._mk||(P._mk=new Int32Array(N)),st=P._st||(P._st=new Int32Array(N));let z=P._z=(P._z|0)+1,c=1,t=0;mk[i]=z;st[t++]=i;
 while(t){const x=st[--t];for(const y of nb(P.n,x,4))if(a[y]===v&&mk[y]!==z){mk[y]=z;st[t++]=y;if(++c>v)return true}}
 z=P._z=P._z+1;let m=1;mk[i]=z;st[t++]=i;while(t&&m<v){const x=st[--t];for(const y of nb(P.n,x,4))if(mk[y]!==z&&(a[y]==null||a[y]===v)){mk[y]=z;st[t++]=y;m++}}return m<v};
const visC=(P,a,k)=>{let lo=1,hi=1;for(const[x,y]of CUR.hex?HX:D4){let j=at(P.n,k,x,y);while(j>=0&&a[j]===0){lo++;hi++;j=at(P.n,j,x,y)}let u=j;while(u>=0&&a[u]!==1){hi++;u=at(P.n,u,x,y)}}return[lo,hi]};
const rowcol=h=>`row or ${h?'diagonal':'column'}`;

const R={
/* ====== RULES SHARED BY NUMBER AND CELL PUZZLES (m:'nc') ====== */
/* -- Sums and counts over rows/columns (or regions) — clues at the line ends */
sum:{m:'nc',...SUMF,d:(r,P)=>`A clue indicates the ${P.m=='c'?'number of dark cells':'sum of numbers'} in its ${r.p=='R'?'region':rowcol(CUR.hex)}.`},
/* ====== NUMBER PUZZLES (m:'n') — every cell gets a number ====== */
/* -- Distinctness inside lines or regions */
lat:{m:'n',d:()=>`Each ${rowcol(CUR.hex)} has distinct numbers.`,chk:(P,r,a,b)=>dup(P.L,a,b),gen:()=>({})},
reg:{m:'n',d:()=>'Each region has distinct numbers.',chk:(P,r,a,b)=>dup(P.G,a,b),gen:()=>({})},
/* -- Relations between nearby cells */
adj:{m:'n',gen:()=>({}),d:r=>`Cells touching by ${gc(r.p.k)} differ by ${['','at least 1','at least 2','at most 2'][r.p.d]}.`,
 chk:(P,r,a,b)=>{const{k,d}=r.p;for(let i=0;i<P.N;i++)if(a[i]!=null)for(const j of nb(P.n,i,k))if(j>i&&a[j]!=null){const x=Math.abs(a[i]-a[j]);if(d==1&&!x||d==2&&x<2||d==3&&x>2){b(i);b(j)}}}},
two:{m:'n',gen:()=>({}),d:()=>'Cells two steps apart in a straight line differ.',
 chk:(P,r,a,b)=>{for(let i=0;i<P.N;i++)if(a[i]!=null)for(const[x,y]of dirs()){const j=at(P.n,i,2*x,2*y);if(j>=0&&a[j]==a[i]){b(i);b(j)}}}},
same:{m:'n',gen:()=>({}),d:r=>`Each cell has ${r.p.lo==r.p.hi?'exactly '+r.p.lo:'at least one'} other cell${r.p.lo>1?'s':''} with the same number ${{t4:'touching it',d2:'two cells away',kn:"a knight's move away"}[r.p.o]}.`,
 chk:(P,r,a,b)=>{const{o,lo,hi}=r.p;for(let i=0;i<P.N;i++){const v=a[i];if(v==null)continue;let c=0,u=0;const q=[];for(const j of nb(P.n,i,0,offs(o))){if(a[j]==null)u++;else if(a[j]==v){c++;q.push(j)}}if(c>hi||c+u<lo){b(i);q.forEach(j=>b(j))}}}},
/* -- Shape of the areas covered by one number */
conS:{m:'n',gen:()=>({}),d:()=>'Cells with the same number are connected.',chk:(P,r,a,b)=>P.dom.forEach(v=>conn(P,a,v,b))},
ssz:{m:'n',gen:()=>({}),d:()=>'Equal numbers form regions whose size is that number.',
 chk:(P,r,a,b)=>{const N=P.N,lab=new Int32Array(N).fill(-1),cs=[];for(let s=0;s<N;s++){if(a[s]==null||lab[s]>=0)continue;const v=a[s],c=cs.length,st=[s],m=[];lab[s]=c;while(st.length){const x=st.pop();m.push(x);for(const y of nb(P.n,x,4))if(a[y]===v&&lab[y]<0){lab[y]=c;st.push(y)}}cs.push([v,m]);if(m.length>v)m.forEach(b)}
  const pl=new Int32Array(N),ps=[];for(let v=1;v<=P.hi;v++){if(!cs.some(c=>c[0]==v))continue;pl.fill(-1);ps.length=0;for(let s=0;s<N;s++){if(pl[s]>=0||a[s]!=null&&a[s]!==v)continue;const st=[s];let m=0;pl[s]=ps.length;while(st.length){const x=st.pop();m++;for(const y of nb(P.n,x,4))if(pl[y]<0&&(a[y]==null||a[y]===v)){pl[y]=ps.length;st.push(y)}}ps.push(m)}
   for(const[w,m]of cs)if(w==v&&ps[pl[m[0]]]<v)m.forEach(b)}}},
/* -- Clues */
vis:{m:'n',d:()=>'A clue indicates the number of cells visible from its end of the line (a cell is visible if its number is higher than all before it).',
 gen:(P,r,s)=>{const o={};for(const t of'ab')P.L.forEach((_,k)=>{let m=0,c=0;for(const i of ec(P,t+k))if(s[i]>m){m=s[i];c++}o[t+k]=c});return o},
 chk:(P,r,a,b)=>{for(const k in r.c){const t=r.c[k],cs=ec(P,k);let m=0,c=0,u=0;for(const i of cs){if(u||a[i]==null)u++;else if(a[i]>m){m=a[i];c++}}if(c>t||c+Math.min(u,P.hi-m)<t||!u&&c!=t){b(k);cs.forEach(i=>a[i]!=null&&b(i))}}},
 pos:(P,r,k)=>endp(P,+k.slice(1),k[0])},
/* ====== CELL PUZZLES (m:'c') — every cell is light or dark ====== */
/* -- Restrictions on dark cells */
nt:{m:'c',gen:()=>({}),d:r=>`Dark cells do not touch by ${gc(r.p)}.`,
 chk:(P,r,a,b)=>{for(let i=0;i<P.N;i++)if(a[i]==1)for(const j of nb(P.n,i,r.p))if(j>i&&a[j]==1){b(i);b(j)}}},
n22:{m:'c',gen:()=>({}),d:()=>'Each corner touches at least one light cell.',
 chk:(P,r,a,b)=>{const n=P.n;if(CUR.hex){for(let i=0;i<P.N;i++)for(let k=0;k<6;k++){const j=at(n,i,...HX[k]),l=at(n,i,...HX[(k+1)%6]);if(j>=0&&l>=0&&a[i]==1&&a[j]==1&&a[l]==1){b(i);b(j);b(l)}}return}for(let i=0;i<P.N;i++)if(i%n<n-1&&i/n<n-1&&[0,1,n,n+1].every(d=>a[i+d]==1))[0,1,n,n+1].forEach(d=>b(i+d))}},
n3:{m:'c',gen:()=>({}),d:()=>'No three dark cells in a row.',
 chk:(P,r,a,b)=>{for(let i=0;i<P.N;i++)for(const[x,y]of CUR.hex?HX.slice(0,3):[[0,1],[1,0]]){const j=at(P.n,i,x,y),k=at(P.n,i,2*x,2*y);if(j>=0&&k>=0&&a[i]==1&&a[j]==1&&a[k]==1){b(i);b(j);b(k)}}}},
conA:{m:'c',gen:()=>({}),d:()=>'Dark cells are connected.',chk:(P,r,a,b)=>conn(P,a,1,b)},
/* -- Restrictions on light cells (these prefer dark cells) */
n3i:{m:'c',gen:()=>({}),d:()=>'No three light cells in a row.',
 chk:(P,r,a,b)=>{for(let i=0;i<P.N;i++)for(const[x,y]of CUR.hex?HX.slice(0,3):[[0,1],[1,0]]){const j=at(P.n,i,x,y),k=at(P.n,i,2*x,2*y);if(j>=0&&k>=0&&a[i]===0&&a[j]===0&&a[k]===0){b(i);b(j);b(k)}}}},
conI:{m:'c',gen:()=>({}),d:()=>'Light cells are connected.',chk:(P,r,a,b)=>conn(P,a,0,b)},
/* -- Balance between light and dark cells */
bal:{m:'c',gen:()=>({}),d:()=>`Each ${rowcol(CUR.hex)} has a balanced number of light and dark cells.`,
 chk:(P,r,a,b)=>{for(const g of P.L){const m=Math.ceil(g.length/2);const on=g.filter(i=>a[i]==1).length,off=g.filter(i=>a[i]==0).length;if(on>m||off>m)g.forEach(i=>a[i]!=null&&b(i))}}},
/* -- Clues: counts on cells */
nbr:{m:'c',d:r=>`A clue indicates the number of dark cells among its ${CUR.hex?6:r.p.k==4?4:8} neighbors${r.p.s?' and itself':''}.`,
 gen:(P,r,s)=>{const o={};for(let i=0;i<P.N;i++)o[i]=nb(P.n,i,r.p.k).reduce((x,j)=>x+s[j],r.p.s?s[i]:0);return o},
 chk:(P,r,a,b)=>{for(const k in r.c){const t=r.c[k],o=nb(P.n,+k,r.p.k).slice();if(r.p.s)o.push(+k);let on=0,u=0;for(const j of o)a[j]==null?u++:on+=a[j];if(on>t||on+u<t){b(k);o.forEach(j=>a[j]!=null&&b(j))}}},
 pos:(P,r,k)=>P.px[k]},
visI:{m:'c',d:()=>'A clue indicates the number of light cells visible from there, visibility is blocked by dark cells.',
 gen:(P,r,s)=>{const o={};for(let i=0;i<P.N;i++)if(s[i]===0)o[i]=visC(P,s,i)[0];return o},
 chk:(P,r,a,b)=>{for(const k in r.c){const[lo,hi]=visC(P,a,+k),t=r.c[k];if(a[k]===1||t<lo||t>hi){b(k);a[k]===1&&b(+k)}}},pos:(P,r,k)=>P.px[k]},
/* -- Numbers printed in every cell */
hit:{m:'c',fix:1,d:()=>`Light cells in the same ${rowcol(CUR.hex)} must have distinct numbers.`,
 gen:(P,r,s)=>{lines(P);const N=P.N,D=Math.max(...P.L.map(l=>l.length))+(CUR.hex?2:0);for(let t=0;t<400;t++){const v=Array(N).fill(0);let ok=1;for(const i of sh([...Array(N).keys()]))if(s[i]===0){const u=new Set,c=[];for(const l of P._ln[i])for(const j of l)if(v[j])u.add(v[j]);for(let x=1;x<=D;x++)if(!u.has(x))c.push(x);if(!c.length){ok=0;break}v[i]=pick(c)}
  if(!ok)continue;for(let i=0;i<N;i++)if(s[i]!==0){const c=[];for(const l of P._ln[i])for(const j of l)if(s[j]===0)c.push(v[j]);v[i]=c.length?pick(c):1+Math.random()*D|0}
  const o={};v.forEach((x,i)=>o[i]=x);return o}return null},
 chk:(P,r,a,b)=>{for(const g of P.L){const sn={};for(const i of g){const v=r.c[i];if(a[i]!==0||v==null)continue;if(v in sn){b(i);b(sn[v]);b(''+i);b(''+sn[v])}else sn[v]=i}}},pos:(P,r,k)=>P.px[k]},
/* ====== EDGE PUZZLES (m:'e') — every edge between cells is a wall or not ====== */
/* -- Walls drawn as paths and loops */
loops:{m:'e',gen:()=>({}),d:()=>'Walls form loops.',
 chk:(P,r,a,b)=>{for(const c of P.cor){let on=0,u=0;for(const e of c)a[e]==null?u++:on+=a[e];if(on>2||on==1&&!u)c.forEach(e=>a[e]==1&&b(e))}}},
one:{m:'e',gen:()=>({}),d:()=>'Walls form a single loop.',
 chk:(P,r,a,b)=>{R.loops.chk(P,r,a,b);const E=[];a.forEach((v,e)=>v==1&&E.push(e));if(!E.length)return;const dg=Array(P.NC).fill(0),ad=[];E.forEach(e=>P.ep[e].forEach(c=>{dg[c]++;(ad[c]=ad[c]||[]).push(e)}));const sn=new Set;
  for(const e of E){if(sn.has(e))continue;const cm=[],st=[e];sn.add(e);let cl=true;while(st.length){const x=st.pop();cm.push(x);for(const c of P.ep[x]){if(dg[c]!=2)cl=false;for(const y of ad[c])if(!sn.has(y)){sn.add(y);st.push(y)}}}if(cl&&cm.length<E.length)E.forEach(x=>cm.includes(x)||b(x))}}},
nodead:{m:'e',gen:()=>({}),d:()=>"Walls don't end abruptly.",chk:(P,r,a,b)=>{for(const c of P.cor){let on=0,u=0;for(const e of c)a[e]==null?u++:on+=a[e];if(on==1&&!u)c.forEach(e=>a[e]==1&&b(e))}}},
nocl:{m:'e',gen:()=>({}),d:()=>'Walls form no closed loop.',chk:(P,r,a,b)=>{
  /* quick test: is there any cycle at all? */
  const p=[...Array(P.NC).keys()],f=x=>p[x]==x?x:p[x]=f(p[x]);let cyc=0;const W=[];
  a.forEach((v,e)=>{if(v!=1)return;W.push(e);const[x,y]=P.ep[e].map(f);if(x==y)cyc=1;else p[x]=y});
  if(!cyc)return;
  /* only walls that lie on a cycle (= that are not bridges of the wall graph) are flagged */
  const adj=Array.from({length:P.NC},()=>[]);W.forEach(e=>P.ep[e].forEach(c=>adj[c].push(e)));
  const disc=new Int32Array(P.NC),low=new Int32Array(P.NC),br=new Set;let t=0;
  for(let s=0;s<P.NC;s++){if(disc[s]||!adj[s].length)continue;disc[s]=low[s]=++t;const st=[[s,-1,0]];
   while(st.length){const fr=st[st.length-1],v=fr[0];
    if(fr[2]<adj[v].length){const e=adj[v][fr[2]++];if(e==fr[1])continue;const w=P.ep[e][0]==v?P.ep[e][1]:P.ep[e][0];
     if(!disc[w]){disc[w]=low[w]=++t;st.push([w,e,0])}else if(disc[w]<low[v])low[v]=disc[w]}
    else{st.pop();if(st.length){const u=st[st.length-1][0];if(low[v]<low[u])low[u]=low[v];if(low[v]>disc[u])br.add(fr[1])}}}}
  W.forEach(e=>{if(!br.has(e))b(e)})}},
/* -- Walls split the grid into regions */
part:{m:'e',gen:()=>({}),d:r=>`Walls split the grid into regions of ${r.p} cells (black cells are left out).`,
 chk:(P,r,a,b)=>{const X=r.p;[uf(P,a,v=>v===0),uf(P,a,v=>v!==1)].forEach((f,m)=>{const sz={};for(let i=0;i<P.N0;i++)if(!P.blk[i]){const k=f(i);sz[k]=(sz[k]||0)+1}
  P.sep.forEach((s,e)=>{if(a[e]==null)return;
   if(m){if(a[e]===1&&s.some(c=>c<P.N0&&!P.blk[c]&&sz[f(c)]<X))b(e);return} /* all the walls around a closed region that is too small */
   const c=s.find(x=>x<P.N0&&!P.blk[x]);if(c!=null&&sz[f(c)]>X&&a[e]===0)b(e)})})},border:1},
sym:{m:'e',gen:()=>({}),d:()=>'Walls split the grid into regions that are invariant by point reflection.',
 chk:(P,r,a,b)=>{const[L,U]=rgn(P,a,b),ls={},us={};for(let i=0;i<P.N0;i++){(ls[L(i)]=ls[L(i)]||[]).push(i);const u=U(i);us[u]=(us[u]||0)+1}
  const k=p=>Math.round(p[0]*50)+','+Math.round(p[1]*50);for(const l in ls){const c=ls[l];if(us[U(c[0])]!=c.length)continue;let sx=0,sy=0;for(const i of c){sx+=P.px[i][0];sy+=P.px[i][1]}sx=2*sx/c.length;sy=2*sy/c.length;
   const S=new Set(c.map(i=>k(P.px[i])));if(c.some(i=>!S.has(k([sx-P.px[i][0],sy-P.px[i][1]])))){c.forEach(i=>P.ce[i].forEach(e=>a[e]===1&&b(e)));continue}
   /* the walls inside the region must be symmetric too */
   const mm=mmap(P);for(const i of c)for(const e of P.ce[i]){const s=P.sep[e],o=s[0]==i?s[1]:s[0];if(o>=P.N0||a[e]==null||L(o)!=L(i))continue;const m=mm.get(mkey([sx-P.mid[e][0],sy-P.mid[e][1]]));if(m!=null&&a[m]!=null&&a[m]!==a[e]){b(e);b(m)}}}},border:1},
rect:{m:'e',gen:()=>({}),d:()=>'Walls split the grid into rectangles.',
 chk:(P,r,a,b)=>{const[L,U]=rgn(P,a,b,1),n=P.n,bx={};for(let i=0;i<P.N0;i++){const l=L(i),x=i%n,y=i/n|0,q=bx[l]||(bx[l]=[x,y,x,y,i]);q[0]=Math.min(q[0],x);q[1]=Math.min(q[1],y);q[2]=Math.max(q[2],x);q[3]=Math.max(q[3],y)}
  for(const l in bx){const[x0,y0,x1,y1,i]=bx[l],u=U(i);let ok=1;for(let y=y0;y<=y1&&ok;y++)for(let x=x0;x<=x1;x++)if(U(y*n+x)!=u){ok=0;break}if(!ok)for(let y=y0;y<=y1;y++)for(let x=x0;x<=x1;x++)P.ce[y*n+x].forEach(e=>a[e]===1&&b(e))}},border:1},
/* -- Clues: walls around a cell, walls crossing a line */
ecnt:{m:'e',d:()=>'Numbers count the walls around the cell.',
 gen:(P,r,s)=>{const o={};P.ce.forEach((c,i)=>{if(!P.blk||!P.blk[i])o[i]=c.reduce((x,e)=>x+s[e],0)});return o},
 chk:(P,r,a,b)=>{for(const k in r.c){const t=r.c[k];let on=0,u=0;for(const e of P.ce[k])a[e]==null?u++:on+=a[e];if(on>t||on+u<t){b(k);P.ce[k].forEach(e=>a[e]!=null&&b(e))}}},
 pos:(P,r,k)=>P.px[k]},
cross:{m:'e',...SUMF,d:()=>`A clue indicates the number of walls crossing its ${rowcol(CUR.hex)}.`},
/* -- Clues: region sizes */
rsz:{m:'e',d:()=>'A number indicates the size of the region its cell is in, or 0 if it is outside.',
 gen:(P,r,s)=>{const f=uf(P,s,v=>v!==1,1),O=P.N0,z={},o={};for(let i=0;i<O;i++)z[f(i)]=(z[f(i)]||0)+1;for(let i=0;i<O;i++)o[i]=f(i)==f(O)?0:z[f(i)];return o},
 chk:(P,r,a,b)=>{const L=uf(P,a,v=>v===0,1),U=uf(P,a,v=>v!==1,1),sz=[{},{}];[L,U].forEach((f,m)=>{for(let i=0;i<P.N0;i++){const k=f(i);sz[m][k]=(sz[m][k]||0)+1}});
  for(const k in r.c){const t=r.c[k],i=+k;if(t?L(i)==L(P.N0)||sz[0][L(i)]>t||sz[1][U(i)]<t:U(i)!=U(P.N0))b(k)}},pos:(P,r,k)=>P.px[k]},
rid:{m:'e',d:()=>'Cells with the same number are in the same region.',
 gen:(P,r,s)=>{const f=uf(P,s,v=>v!==1,1),O=P.N0,id={},o={};let c=0;for(let i=0;i<O;i++){const k=f(i);if(k==f(O))o[i]=0;else{if(!id[k])id[k]=++c;o[i]=id[k]}}return o},
 chk:(P,r,a,b)=>{const L=uf(P,a,v=>v===0,1),U=uf(P,a,v=>v!==1,1),O=P.N0,ks=Object.keys(r.c);for(const i of ks){const t=r.c[i];if(t?L(+i)==L(O):U(+i)!=U(O))b(i);for(const j of ks)if(+i<+j){const u=r.c[j];if(t!=u&&L(+i)==L(+j)||t==u&&t&&U(+i)!=U(+j)){b(i);b(j)}}}},pos:(P,r,k)=>P.px[k]},
psz:{m:'e',d:()=>'Walls split the grid into regions, numbers correspond to the size of the region.',
 gen:(P,r,s)=>{const f=uf(P,s,v=>v!==1),z={},o={};for(let i=0;i<P.N0;i++)z[f(i)]=(z[f(i)]||0)+1;for(let i=0;i<P.N0;i++)o[i]=z[f(i)];return o},
 chk:(P,r,a,b)=>{const[L,U]=rgn(P,a,b),ls={},us={};for(let i=0;i<P.N0;i++){ls[L(i)]=(ls[L(i)]||0)+1;us[U(i)]=(us[U(i)]||0)+1}const by={};for(const k in r.c){const t=r.c[k],i=+k;if(ls[L(i)]>t||us[U(i)]<t)b(k);(by[L(i)]=by[L(i)]||[]).push(k)}
  for(const l in by)if(new Set(by[l].map(k=>r.c[k])).size>1)by[l].forEach(b)}, /* different numbers that are no longer separated */
 pos:(P,r,k)=>P.px[k],border:1}
};

/* ============================================================================
   WHICH RULES MAY BE COMBINED
   A random puzzle never uses a combination listed here. Each entry is
     [kind, [rules that must all be present], why, optional test(ruleA, ruleB, isHex)]
   and applies only when the test (if any) returns true. Kinds:
     redundant    one rule already implies the other, so one of them would teach nothing
     incompatible the rules contradict each other, or leave a degenerate / forced puzzle
     clash        both rules print a number in the same cells
   ========================================================================== */
const CONFLICTS=[
 /* --- cell puzzles --- */
 ['redundant',   ['nt','conI'], 'dark cells that never touch (also diagonally, or on a hex grid) cannot cut the light cells apart',(nt,c,hx)=>hx||nt.p==8],
 ['redundant',   ['nt','n22'],  'a 2x2 block (or 3 mutually touching hex cells) of dark cells would touch'],
 ['redundant',   ['nt','n3'],   'three dark cells in a line would touch (diagonal lines are not covered by orthogonal touching)',(nt,n3,hx)=>hx||nt.p==8],
 ['incompatible',['nt','conA'], 'dark cells that cannot touch cannot be connected: at most one could be dark'],
 ['incompatible',['nt','n3i'],  'with no touching dark cells, some line keeps three light cells in a row, or the pattern is forced',(nt,n3i,hx)=>hx||nt.p==8],
 /* --- number puzzles --- */
 ['redundant',   ['lat','adj'], 'distinct numbers in every line already make neighbours in a line differ',(lat,adj,hx)=>adj.p.d==1&&(hx||adj.p.k==4)],
 ['redundant',   ['lat','two'], 'on a hex grid cells two steps apart are in the same line, so they already differ',(lat,two,hx)=>hx],
 ['incompatible',['lat','same'],'"same number nearby" needs equal numbers in a line, except for knight moves',(lat,sm)=>sm.p.o!='kn'],
 ['incompatible',['same','adj'], 'touching cells cannot both have to be equal and to differ',(sm,adj)=>sm.p.o=='t4'&&adj.p.d<3],
 ['incompatible',['same','two'], 'cells two steps apart cannot both have to be equal and to differ',(sm,two)=>sm.p.o=='d2'],
 ['incompatible',['conS','lat'], 'one connected area per number needs repeated numbers in lines'],
 ['incompatible',['conS','adj'], 'one connected area per number conflicts with neighbours that must differ or be close'],
 ['incompatible',['sum','vis'],  'a puzzle would have two different clue sets on the same line ends'],
 /* regions of equal numbers (ssz) */
 ['incompatible',['ssz','lat'],  'regions of equal numbers need repeated numbers in lines'],
 ['incompatible',['ssz','reg'],  'regions of equal numbers conflict with distinct numbers per region'],
 ['incompatible',['ssz','conS'], 'ssz allows several regions per number, conS allows only one'],
 ['incompatible',['ssz','two'],  'regions of equal numbers contain cells two steps apart'],
 ['incompatible',['ssz','vis'],  'visibility clues assume distinct numbers in a line'],
 ['incompatible',['ssz','same'], 'equal-neighbour counts conflict with region sizes'],
 ['incompatible',['ssz','adj'],  'touching cells of a region are equal; only "differ by at most 2" is compatible',(ssz,adj)=>adj.p.d!=3],
 /* --- cell clues printed in cells --- */
 ['clash',       ['nbr','visI'], 'both put numbers in cells'],
 ['clash',       ['nbr','hit'],  'both put numbers in cells'],
 ['clash',       ['visI','hit'], 'both put numbers in cells'],
 /* --- edge puzzles --- */
 ['redundant',   ['sym','rect'], 'a rectangle is always symmetric: rectangles are the stricter rule'],
 ['incompatible',['rect'],       'rectangles need a square grid',(rect,_,hx)=>hx],
 ['clash',       ['psz','ecnt'], 'both put numbers in cells'],
 ['redundant',   ['rect','nodead'],'rectangles never leave a wall ending abruptly'],
];
/* the first listed conflict of a spec, or null */
function conflict(sp){const hx=sp.g!='s',f=t=>sp.rules.find(r=>r.t==t);
 for(const[kind,ts,why,test]of CONFLICTS){const rs=ts.map(f);if(rs.every(Boolean)&&(!test||test(rs[0],rs[1],hx)))return{kind,rules:ts,why}}return null}

/* A cell puzzle needs at least one rule that forces cells to be DARK; the others
   (no touching, no 2x2, connected...) are all satisfied by an all-light grid. */
const ACT=['bal','sum','nbr','n3i','visI'];

const PAR={sum:()=>pick(['L','R']),adj:()=>({k:pick([4,8]),d:pick([1,2,3])}),nt:()=>pick([4,8]),nbr:()=>({k:pick([4,8]),s:pick([0,1])}),part:()=>pick([5,6,7,8,9]),
 same:h=>{const[lo,hi]=pick([[1,99],[1,1],[2,2]]);return{o:pick(h?['t4','d2']:['t4','d2','kn']),lo,hi}}};
function newSpec(){let s;do s=newSpec0();while(conflict(s));return s}
/* ---- HOW OFTEN RULES COME UP: edit these numbers ----
   RW   weight of each rule when random rules are drawn (default 1; 2 = twice as likely, 0.5 = half as likely, 0 = never when avoidable).
        It decides which rules are drawn for number and cell puzzles, which companion clues and which base rule (loops/one/nodead) edge puzzles get.
   FAM  weight of each family of edge puzzles: loop (loops/one/nodead), part, nocl, sym, rect, psz
   PND  chance (0 to 1) that 'nodead' is added to a part, sym or psz edge puzzle */
const RW={nodead:3},FAM={loop:1,part:1,nocl:1,sym:1,rect:1,psz:1},PND=.6;
const wt=t=>RW[t]??1,wsh=(a,f=wt)=>a.filter(t=>f(t)>0).map(t=>[Math.random()**(1/f(t)),t]).sort((x,y)=>y[0]-x[0]).map(x=>x[1]).concat(a.filter(t=>f(t)<=0));
function newSpec0(){const m=pick(['n','c','e']),g=pick(['s','h','o']);let ts;
 if(m=='e'){const fam=wsh(Object.keys(FAM),f=>FAM[f])[0],k=1+Math.random()*2|0,nd=()=>Math.random()<PND?['nodead']:[];
  if(fam=='loop'){const b=wsh(['loops','one','nodead'])[0];ts=[b,...wsh([wsh(b=='nodead'?['ecnt']:['ecnt','rsz','rid'])[0],'cross']).slice(0,k)]}
  else if(fam=='part')ts=['part',...wsh(['ecnt','cross']).slice(0,k),...nd()];
  else if(fam=='nocl')ts=['nocl',...wsh(['ecnt','cross']).slice(0,k)];
  else if(fam=='psz')ts=['psz','cross',...nd()];
  else{const x=wsh(['ecnt','cross','psz']).slice(0,k);ts=[fam,...(x.includes('psz')?x.filter(t=>t!='ecnt'):x),...(fam=='sym'?nd():[])]}}
 else if(m=='c'&&Math.random()<.2)ts=['hit','nt',...(g=='s'?['conI']:[])]; /* Hitori-like */
 else if(m=='n'&&Math.random()<.2)ts=['ssz','sum']; /* Fillomino-like */
 else{const pool=Object.keys(R).filter(t=>R[t].m.includes(m)&&t!='hit'&&t!='ssz');ts=wsh(pool).slice(0,2+Math.random()*3|0);
  /* at least one rule must force some cells to be dark, otherwise all-light is a trivial solution */
  if(m=='c'&&!ts.some(t=>ACT.includes(t)))ts[ts.length-1]=wsh(ACT)[0]}
 const rules=ts.map(t=>({t,p:PAR[t]?PAR[t](g!='s'):null}));
 if(ts.includes('hit'))rules.find(r=>r.t=='nt').p=4;
 if(ts.includes('ssz'))rules.find(r=>r.t=='sum').p='L';
 return{m,g,rules}}
function check(P,rules,a){CUR=P;const bad=new Set;rules.forEach((r,ri)=>R[r.t].chk(P,r,a,x=>bad.add(typeof x=='string'?ri+'|'+x:x)));return bad}
function peers(P){if(P._pe)return P._pe;const n=P.n,N=P.N,pe=[];for(let i=0;i<N;i++)pe.push(new Set);
 const grp=g=>g.forEach(l=>l.forEach(i=>l.forEach(j=>j!=i&&pe[i].add(j))));grp(P.L);if(P.G)grp(P.G);
 for(let i=0;i<N;i++){for(const o of[nb(n,i,8),nb(n,i,0,offs('d2'))].concat(P.hex?[]:[nb(n,i,0,offs('kn'))]))for(const j of o)pe[i].add(j)}
 return P._pe=pe.map(s=>[...s])}
const LOC={
 lat:(P,r,a,j)=>{const v=a[j];for(const l of P._ln[j])for(const k of l)if(k!=j&&a[k]===v)return true;return false},
 reg:(P,r,a,j)=>{const v=a[j];for(const k of P.G[P.reg[j]])if(k!=j&&a[k]===v)return true;return false},
 adj:(P,r,a,j)=>{const{k,d}=r.p;for(const u of nb(P.n,j,k))if(a[u]!=null){const x=Math.abs(a[j]-a[u]);if(d==1&&!x||d==2&&x<2||d==3&&x>2)return true}return false},
 two:(P,r,a,j)=>{for(const[x,y]of dirs()){const u=at(P.n,j,2*x,2*y);if(u>=0&&a[u]===a[j])return true}return false},
 ssz:(P,r,a,j)=>{if(sszBad(P,a,j))return true;for(const u of nb(P.n,j,4))if(a[u]!=null&&a[u]!==a[j]&&sszBad(P,a,u))return true;return false},
 same:(P,r,a,j)=>{const{o,lo,hi}=r.p,of=offs(o),ns=nb(P.n,j,0,of);for(const i of[j,...ns]){const v=a[i];if(v==null)continue;let c=0,u=0;for(const x of nb(P.n,i,0,of)){if(a[x]==null)u++;else if(a[x]==v)c++}if(c>hi||c+u<lo)return true}return false}};
function lines(P){if(!P._ln){P._ln=Array.from({length:P.N},()=>[]);P.L.forEach(l=>l.forEach(i=>P._ln[i].push(l)))}}
function solveN(P,rules,giv,max,budget,rand,ms){CUR=P;lines(P);const N=P.N,hi=P.hi,full=(1<<hi)-1,pe=peers(P),pc=m=>{let c=0;while(m){m&=m-1;c++}return c},t0=Date.now();
 let a=giv.slice(),dm=new Int32Array(N),cnt=0,work=0,first=null,over=false;
 for(let i=0;i<N;i++)dm[i]=a[i]==null?full:0;
 const ok=()=>{if(++work>budget||(work&127)==0&&Date.now()-t0>ms)over=true;return!check(P,rules,a).size};
 let fl=0;const fb=()=>{fl=1},viol=j=>{for(const r of rules){const f=LOC[r.t];if(f){if(f(P,r,a,j))return true}else if(r.t!='conS'){fl=0;R[r.t].chk(P,r,a,fb);if(fl)return true}}return false},
 okL=j=>{if(++work>budget||(work&255)==0&&Date.now()-t0>ms)over=true;return!viol(j)};
 const probe=i=>{let m=dm[i],r=0;for(let v=1;v<=hi&&!over;v++)if(m>>(v-1)&1){a[i]=v;if(okL(i))r|=1<<(v-1)}a[i]=null;return r};
 const prop=q=>{const inq=new Set(q);while(q.length&&!over){const j=q.pop();inq.delete(j);if(a[j]!=null)continue;const m=probe(j);if(!m)return false;dm[j]=m;if(!(m&(m-1))){a[j]=31-Math.clz32(m)+1;for(const k of pe[j])if(a[k]==null&&!inq.has(k)){inq.add(k);q.push(k)}}}return!over};
 const rec=()=>{let b=-1,bc=99;for(let i=0;i<N;i++)if(a[i]==null){const c=pc(dm[i]);if(c<bc){bc=c;b=i}}
  if(b<0){if(ok()){cnt++;if(!first)first=a.slice()}return}
  const vs=[];for(let v=1;v<=hi;v++)if(dm[b]>>(v-1)&1)vs.push(v);if(rand)sh(vs);
  for(const v of vs){if(over)return;const sa=a.slice(),sd=dm.slice();a[b]=v;dm[b]=1<<(v-1);
   if(ok()&&prop(pe[b].filter(k=>a[k]==null)))rec();a=sa;dm.set(sd);if(cnt>=max||over)return}};
 const free=[];for(let i=0;i<N;i++)if(a[i]==null)free.push(i);
 if(prop(free))rec();return{cnt,first,over}}
function solve(P,rules,giv,max,cap,rand){if(P.m=='n'){if(!rand)return solveN(P,rules,giv,max,cap*250*TS,0,700*TS);const t0=Date.now();let r;for(let t=0;t<80*TS&&Date.now()-t0<1500*TS;t++){r=solveN(P,rules,giv,max,P.N*P.hi*40*TS,1,400*TS);if(r.first||!r.over)return r}return r}return solveOld(P,rules,giv,max,cap,rand)}
function solveOld(P,rules,giv,max,cap,rand){const a=giv.slice(),free=P.ord.filter(i=>a[i]==null);let cnt=0,nodes=0,first=null;
 (function go(k){if(nodes>cap||cnt>=max)return;if(k==free.length){cnt++;if(!first)first=a.slice();return}
  const i=free[k];for(const v of rand?sh(P.dom.slice()):P.dom){a[i]=v;nodes++;if(!check(P,rules,a).size)go(k+1);if(cnt>=max||nodes>cap)break}a[i]=null})(0);
 return{cnt,first,over:nodes>cap}}
function mkReg(P,K,cap){const N=P.N,id=Array(N).fill(-1),sz=Array(K).fill(0);sh([...Array(N).keys()]).slice(0,K).forEach((c,k)=>{id[c]=k;sz[k]=1});
 for(let left=N-K;left;left--){const cd=[];for(let i=0;i<N;i++)if(id[i]<0)for(const j of nb(P.n,i,4))if(id[j]>=0&&sz[id[j]]<cap)cd.push([i,id[j]]);if(!cd.length)return null;const mn=Math.min(...cd.map(c=>sz[c[1]])),[i,k]=pick(cd.filter(c=>sz[c[1]]==mn));id[i]=k;sz[k]++}return id}
function mkPart(P,X){for(let t=0;t<300;t++){const q=mkPart1(P,X,Math.max(1,Math.floor(P.N0/X)-(t>150?1:0)));if(q)return q}}
function mkPart1(P,X,K){const n=P.n,N=P.N0,id=Array(N).fill(-1),sz=Array(K).fill(0);sh([...Array(N).keys()]).slice(0,K).forEach((c,k)=>{id[c]=k;sz[k]=1});
 for(let left=K*(X-1);left;left--){const cd=[];for(let i=0;i<N;i++)if(id[i]<0)for(const j of nb(n,i,4))if(id[j]>=0&&sz[id[j]]<X)cd.push([i,id[j]]);if(!cd.length)return null;const[i,k]=pick(cd);id[i]=k;sz[k]++}
 return{blk:id.map(x=>x<0),f:P.sep.map(([a,b])=>(a==N?-2:id[a])!=(b==N?-2:id[b])?1:0)}}
function mkP(n,sp){const m=sp.m,E=m=='e',g=sp.g,P={n,m,hex:g!='s'},A=[...Array(n)];CUR=P;
 {const cs=[];
  if(g=='s')A.forEach((_,r)=>A.forEach((_,c)=>cs.push([c,r])));
  else if(g=='o')A.forEach((_,r)=>A.forEach((_,c)=>cs.push([c-((r-(r&1))>>1),r])));
  else{const od=n&1,s=od?(n+1)/2:n/2+1,lo=(od?1:2)-s,hi=s-1;/* odd: regular hexagon; even: three alternate sides are one cell shorter */for(let r=lo;r<=hi;r++)for(let q=lo;q<=hi;q++)if(q+r>=lo&&q+r<=hi)cs.push([q,r])}
  P.N=cs.length;P.q=cs.map(c=>c[0]);P.r=cs.map(c=>c[1]);P.idx=new Map(cs.map((c,i)=>[(c[0]+40)*100+c[1]+40,i]));P.ord=[...Array(P.N).keys()];
  const S=1/Math.sqrt(3),an=k=>(60*k-30)*Math.PI/180;
  P.px=cs.map(([q,r])=>P.hex?[q+r/2,r*1.5*S]:[q+1.5,r+1.5]);
  P.poly=P.px.map(([x,y])=>P.hex?[...Array(6)].map((_,k)=>[x+S*Math.cos(an(k)),y+S*Math.sin(an(k))]):[[x-.5,y-.5],[x+.5,y-.5],[x+.5,y+.5],[x-.5,y+.5]]);
  const xs=P.poly.flat().map(p=>p[0]),ys=P.poly.flat().map(p=>p[1]),x0=Math.min(...xs),y0=Math.min(...ys);P.vb=[x0-1,y0-1,Math.max(...xs)-x0+2,Math.max(...ys)-y0+2];
  P.L=[];P.Ld=[];(P.hex?[0,1,2]:[0,1]).forEach(f=>{const mp={};cs.forEach(([q,r],i)=>{const k=f==0?r:f==1?q:q+r;(mp[k]=mp[k]||[]).push(i)});
   Object.keys(mp).map(Number).sort((a,b)=>a-b).forEach(k=>{const l=mp[k].sort((x,y)=>f==0?P.q[x]-P.q[y]:P.r[x]-P.r[y]);if(l.length>1){P.L.push(l);P.Ld.push([P.px[l[1]][0]-P.px[l[0]][0],P.px[l[1]][1]-P.px[l[0]][1]])}})});
  P.lo=m=='n'?1:0;P.hi=m=='n'?Math.max(...P.L.map(l=>l.length)):1;P.dom=m=='n'?[...Array(P.hi)].map((_,i)=>i+1):[0,1];
  const K=P.hex?Math.ceil(P.N/Math.max(...P.L.map(l=>l.length)))+1:n,cap=P.hex?Math.max(...P.L.map(l=>l.length)):n;if(sp.rules.some(r=>r.t=='reg'||r.t=='sum'&&r.p=='R')){let id;do id=mkReg(P,K,cap);while(!id);P.reg=id;P.G=[...Array(K)].map(()=>[]);id.forEach((k,i)=>P.G[k].push(i))}}
 if(E){const pk=p=>Math.round(p[0]*100)+','+Math.round(p[1]*100),cm=new Map,em=new Map,O=P.N;P.N0=O;P.cpx=[];P.ep=[];P.sep=[];P.cor=[];P.ce=P.px.map(()=>[]);
  P.poly.forEach((pl,i)=>{const ids=pl.map(p=>{const k=pk(p);if(!cm.has(k)){cm.set(k,P.cpx.length);P.cpx.push(p);P.cor.push([])}return cm.get(k)});
   ids.forEach((c,k)=>{const d=ids[(k+1)%ids.length],key=Math.min(c,d)+','+Math.max(c,d);let e=em.get(key);if(e==null){e=P.ep.length;em.set(key,e);P.ep.push([c,d]);P.sep.push([i,O]);P.cor[c].push(e);P.cor[d].push(e)}else P.sep[e][1]=i;P.ce[i].push(e)})});
  P.NC=P.cpx.length;P.N=P.ep.length;P.mid=P.ep.map(([a,b])=>[(P.cpx[a][0]+P.cpx[b][0])/2,(P.cpx[a][1]+P.cpx[b][1])/2]);
  P.ord=[...Array(P.N).keys()].sort((a,b)=>Math.round(P.mid[a][1]*100)-Math.round(P.mid[b][1]*100)||P.mid[a][0]-P.mid[b][0]);
  const pe={};P.sep.forEach(([a,b],e)=>pe[a+','+b]=pe[b+','+a]=e);
  P.LE=P.L.map((l,li)=>{const d=P.Ld[li],end=(c,s)=>{const q=[P.px[c][0]+s*d[0]/2,P.px[c][1]+s*d[1]/2],ds=e=>Math.hypot(P.mid[e][0]-q[0],P.mid[e][1]-q[1]);return P.ce[c].reduce((m,e)=>ds(e)<ds(m)?e:m)};
   const o=[end(l[0],-1)];for(let i=0;i<l.length-1;i++)o.push(pe[l[i]+','+l[i+1]]);o.push(end(l[l.length-1],1));return o})}
 return P}
/* walls inside the regions (mirrored for 'sym'), only ones that dead-end and keep every region in one piece, so none when nodead is on */
function inner(P,asg,w,cen,nod){if(nod)return w;const N=P.N0,O=P.N,mm=mmap(P),K=new Set(asg).size,inside=e=>{const[x,y]=P.sep[e];return y<N&&asg[x]==asg[y]},
 mir=e=>{if(!cen)return e;const z=cen[asg[P.sep[e][0]]],m=P.mid[e],j=mm.get(mkey([2*z[0]-m[0],2*z[1]-m[1]]));return j!=null&&inside(j)?j:-1};
 const v=w.slice(),one=()=>{const f=uf(P,v,x=>x===0),q=new Set;for(let i=0;i<N;i++)q.add(f(i));return q.size==K};
 const cand=[];for(let e=0;e<O;e++)if(inside(e)&&mir(e)>=0)cand.push(e);sh(cand);
 for(let t=1+Math.random()*(N/8)|0;t&&cand.length;){const e=cand.pop(),m=mir(e);if(v[e])continue;v[e]=v[m]=1;if(one())t--;else v[e]=v[m]=0}
 return v}
/* a single loop: the border of a random blob of at least min cells (no holes, no pinches); null if none is found */
function mkLoop(P,min){const N=P.N0,O=N,hi=Math.max(min,Math.floor(N*.6)),one=[{t:'one',p:null,c:{}}];
 for(let t=0;t<300;t++){const tg=min+(Math.random()*(hi-min+1)|0),ins=new Set([pick([...Array(N).keys()])]);
  while(ins.size<tg){const cd=[];for(const i of ins)for(const j of nb(P.n,i,4))if(!ins.has(j))cd.push(j);if(!cd.length)break;ins.add(pick(cd))}
  if(ins.size<min)continue;const f=P.sep.map(([x,y])=>y==O?(ins.has(x)?1:0):ins.has(x)!=ins.has(y)?1:0);if(!check(P,one,f).size)return f}
 return null}
function mkRegions(P,kind,nod){const N=P.N0,n=P.n,cen=[];let asg=Array(N).fill(-1);
 if(kind=='rect'){let K=0;for(let s=0;s<N;s++){if(asg[s]>=0)continue;const x=s%n,y=s/n|0;let W=0;while(x+W<n&&asg[s+W]<0)W++;const w=1+(Math.random()*Math.min(W,5)|0);let h=1;while(y+h<n&&h<5&&[...Array(w).keys()].every(d=>asg[s+h*n+d]<0))h++;h=1+(Math.random()*h|0);
  for(let dy=0;dy<h;dy++)for(let dx=0;dx<w;dx++)asg[s+dy*n+dx]=K;K++}}
 else if(kind=='sym'){const key=p=>Math.round(p[0]*50)+','+Math.round(p[1]*50),kc=new Map(P.px.map((p,i)=>[key(p),i]));let K=0;
  for(const s of sh([...Array(N).keys()])){if(asg[s]>=0)continue;let cells=[s],z=P.px[s];
   if(Math.random()<.5){const ns=nb(n,s,4).filter(j=>asg[j]<0);if(ns.length){const d=pick(ns);cells=[s,d];z=[(P.px[s][0]+P.px[d][0])/2,(P.px[s][1]+P.px[d][1])/2]}}
   cells.forEach(c=>asg[c]=K);cen[K]=z;const tg=2+Math.random()*7|0;
   while(cells.length<tg){const cd=[];for(const c of cells)for(const j of nb(n,c,4))if(asg[j]<0){const m=kc.get(key([2*z[0]-P.px[j][0],2*z[1]-P.px[j][1]]));if(m!=null&&asg[m]<0)cd.push([j,m])}
    if(!cd.length)break;const[j,m]=pick(cd);asg[j]=K;cells.push(j);if(m!=j){asg[m]=K;cells.push(m)}}K++}}
 else{const K=Math.max(2,Math.round(N/(3+Math.random()*3)));sh([...Array(N).keys()]).slice(0,K).forEach((c,k)=>asg[c]=k);
  for(let left=N-K;left;left--){const cd=[];for(let i=0;i<N;i++)if(asg[i]<0)for(const j of nb(n,i,4))if(asg[j]>=0)cd.push([i,asg[j]]);const[i,k]=pick(cd);asg[i]=k}}
 const w=P.sep.map(([a,b])=>b==N||asg[a]!=asg[b]?1:0);return kind=='rect'?w:inner(P,asg,w,kind=='sym'?cen:null,nod)}
function view(Q){const g=Array(Q.P.N).fill(null);Q.rules.forEach(r=>r.c={});Q.items.forEach((it,k)=>{if(Q.act.has(k))it.g!=null?g[it.g]=it.v:Q.rules[it.r].c[it.k]=it.v});Q.giv=g}
function tryBuild(n,spec){const P=mkP(n,spec);CUR=P;const rules=spec.rules.map(x=>({t:x.t,p:x.p,c:{}})),pt=rules.find(r=>r.t=='part'),has=t=>rules.some(r=>r.t==t);let f;
 if(pt){const q=mkPart(P,pt.p);if(!q)return;f=q.f;P.blk=q.blk}else if(has('sym')||has('rect')||has('psz')){f=mkRegions(P,has('sym')?'sym':has('rect')?'rect':'rnd',has('nodead'));if(check(P,rules,f).size)return}else if(has('one')){f=mkLoop(P,2*n);if(!f)return}else f=solve(P,rules,Array(P.N).fill(null),1,(n>7?1000:3000)*TS,1).first;
 if(!f||!pt&&spec.m!='n'&&f.reduce((x,y)=>x+y,0)<(spec.m=='e'?4:n))return;
 const items=f.map((v,i)=>({g:i,v}));if(pt)items.forEach(it=>{if(P.sep[it.g].some(c=>P.blk[c]))it.fix=1});
 if(rules.some(r=>R[r.t].border))items.forEach(it=>{if(P.sep[it.g][1]==P.N0)it.fix=1}); /* the border is a wall for these rules: draw it already */
 let nog=0;rules.forEach((r,ri)=>{const c=R[r.t].gen(P,r,f);if(!c||R[r.t].fix&&!Object.keys(c).length){nog=1;return}for(const k in c)items.push({r:ri,k,v:c[k],fix:R[r.t].fix})});if(nog)return;
 const Q={P,spec,rules,items,sol:f,act:new Set(items.keys()),p:Array(P.N).fill(null),nt:Array.from({length:P.N},()=>[]),hist:[],fut:[],nm:0};
 const lim=Math.floor(P.N/2),gc=()=>[...Q.act].filter(k=>items[k].g!=null&&!items[k].fix).length;
 for(const c of[1,4]){if(c>1&&gc()<=lim)break;const cap=(n<7?1000:n<9?300:150)*c*TS;for(const k of sh([...Q.act]).sort((x,y)=>(items[x].g==null)-(items[y].g==null))){if(items[k].fix||c>1&&items[k].g==null)continue;if(c>1&&gc()<=lim)break;Q.act.delete(k);view(Q);const q=solve(P,rules,Q.giv,2,cap);if(q.cnt!=1||q.over)Q.act.add(k)}}
 if(gc()>lim)return;
 Q.H=[...Q.act];Q.M=sh(items.map((_,k)=>k).filter(k=>!Q.act.has(k)));return Q}
function make(n,spec){let Q;const g=sp=>{for(let t=0;t<2;t++){const q=tryBuild(n,sp);if(q)return q}};const t0=Date.now(),fb={m:'e',g:'s',rules:[{t:'nocl',p:null},{t:'ecnt',p:null}]};if(spec)Q=g(spec);while(!Q)Q=g(Date.now()-t0>6000*TS?fb:newSpec());return Q}
/* ---- worker entry point: lib.js is loaded directly as a Web Worker (see index.html and stats.html) ---- */
if(typeof WorkerGlobalScope!='undefined'&&self instanceof WorkerGlobalScope){
 const strip=Q=>{if(Q)for(const k of["_nb","_pe","_ln","_mk","_st","_z","_mm"])delete Q.P[k];return Q};
 onmessage=e=>{const{id,n,spec,ts,stat}=e.data;TS=ts||1;
  if(stat){/* one single attempt, for statistics: random spec, no fallback */
   const sp=newSpec(),t0=Date.now();let Q=null,err=null;try{Q=tryBuild(n,sp)}catch(x){err=String(x)}
   postMessage({id,stat:{spec:sp,ok:!!Q,ms:Date.now()-t0,err,n,clues:Q?clueStats(Q):null}});return}
  postMessage({id,Q:strip(make(n,spec))})}}
/* clue counts of the hard puzzle (the minimal clue set Q.H) */
function clueStats(Q){const c={num:0,light:0,dark:0,on:0,off:0,side:0,region:0,other:0},P=Q.P;
 for(const k of Q.H){const it=Q.items[k];
  if(it.g!=null){if(P.m=='n')c.num++;else if(P.m=='c')it.v==1?c.dark++:c.light++;else it.v==1?c.on++:c.off++}
  else{const r=Q.rules[it.r];
   if(r.t=='sum'&&r.p=='R')c.region++;else if(r.t=='sum'||r.t=='cross'||r.t=='vis')c.side++;else c.other++}}
 return c}
