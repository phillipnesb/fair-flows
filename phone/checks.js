// Covenant phone checks: the proved rules re-implemented in plain JavaScript and tested on
// thousands of deterministic random cases. Same code runs in a browser and in Node.
// It does NOT run the Lean proofs; it shows on your own device that the rules hold on every
// case tried, and that the page computes the same report as everyone else's.
function rng32(seed){let a=seed>>>0;return function(){a=(a+0x6D2B79F5)>>>0;let t=a;t=Math.imul(t^(t>>>15),t|1);t^=t+Math.imul(t^(t>>>7),t|61);return((t^(t>>>14))>>>0);};}
const hg=(x,y)=>(y+2<=x)?Math.floor((x-y)/2):0;
const amount=(c,x,y)=>Math.min(Math.max(x-c,0),hg(x,y));
function move(c,f,u,v){if(u===v)return 0;const t=amount(c,f[u],f[v]);f[u]-=t;f[v]+=t;return t;}
const sum=f=>f.reduce((a,b)=>a+b,0), sq=f=>f.reduce((a,b)=>a+b*b,0);
const excess=f=>sq(f)-Math.floor(sum(f)*sum(f)/f.length);
function settle(c,f,pairs){let sweeps=0,prod=0;for(;;){let m=0;for(const[u,v]of pairs){if(move(c,f,u,v)){m++;prod++;}}if(!m)return{sweeps,prod};sweeps++;}}
const complete=n=>{const p=[];for(let u=0;u<n;u++)for(let v=0;v<n;v++)if(u!==v)p.push([u,v]);return p;};
function fairShares(total,n){const f=new Array(n).fill(0);f[0]=total;settle(0,f,complete(n));return f;}

function runChecks(){
  const R=rng32(20261130), r=n=>R()%n, out=[];
  const group=(name,basis,fn)=>{let n=0,bad=0;const ck=c=>{n++;if(!c)bad++;};fn(ck);out.push({name,basis,cases:n,failed:bad});};
  group('Running example','Examples.ex_run_sweep',ck=>{const f=[40,12,20];ck(excess(f)===416);move(10,f,0,1);move(10,f,2,1);ck(f.join()==='26,26,20');ck(sum(f)===72&&excess(f)===24);});
  group('Conservation and floor (F1)','sweep_sumOver, sweep_lower_bound',ck=>{for(let i=0;i<2000;i++){const n=2+r(6),c=r(20),f=Array.from({length:n},()=>c+r(300)),S=sum(f);for(let k=0;k<12;k++)move(c,f,r(n),r(n));ck(sum(f)===S);ck(Math.min(...f)>=c);}});
  group('Exact dissipation (F2)','transfer_dissipation',ck=>{for(let i=0;i<3000;i++){const f=[r(500),r(500)],x=f[0],y=f[1],q=sq(f),t=move(0,f,0,1);ck(sq(f)+2*t*(x-y-t)===q);if(t)ck(sq(f)+2<=q);}});
  group('Convergence clock (F4)','productiveCount_le',ck=>{for(let i=0;i<400;i++){const n=2+r(6),f=Array.from({length:n},()=>r(120)),E=excess(f),res=settle(0,f,complete(n));ck(res.prod<=Math.floor(E/2));}});
  group('Fair shares','System.rebalance_fair',ck=>{for(let i=0;i<500;i++){const n=1+r(8),T=r(500),f=fairShares(T,n),q=Math.floor(T/n);ck(sum(f)===T);ck(f.every(v=>v===q||v===q+1));ck(f.filter(v=>v===q+1).length===T%n);}});
  group('Diameter law (F5)','sweep_reaches_spread_le',ck=>{for(let i=0;i<300;i++){const n=3+r(8),f=Array.from({length:n},()=>r(200)),p=[];for(let k=0;k<n;k++){p.push([k,(k+1)%n]);p.push([(k+1)%n,k]);}settle(0,f,p);ck(Math.max(...f)-Math.min(...f)<=Math.floor(n/2));ck(p.every(([u,v])=>f[u]<=f[v]+1));}});
  group('Disjoint moves commute','Parallel.guardedShift_comm',ck=>{for(let i=0;i<2000;i++){const c=r(4),f=Array.from({length:6},()=>r(60)),idx=[0,1,2,3,4,5];for(let k=5;k>0;k--){const j=r(k+1);[idx[k],idx[j]]=[idx[j],idx[k]];}const[u,v,a,b]=idx,g=f.slice(),h=f.slice();move(c,g,u,v);move(c,g,a,b);move(c,h,a,b);move(c,h,u,v);ck(g.join()===h.join());}});
  group('Lossy ledger','Commons.lossy_ledger, lossy_floor',ck=>{for(let i=0;i<2000;i++){const c=r(10),x=c+r(300),y=c+r(300),div=5+r(20),t=amount(c,x,y),d=t-Math.floor(t/div);ck((x-t)+(y+d)+(t-d)===x+y);ck(x-t>=c);if(t)ck((x-t)*(x-t)+(y+d)*(y+d)<x*x+y*y);}});
  group('Protected account','Commons.protected_never_decreases',ck=>{for(let i=0;i<1000;i++){const f=Array.from({length:5},()=>r(100)),e=f[4];for(let k=0;k<12;k++)move(0,f,r(4),r(5));ck(f[4]>=e);}});
  group('Relay copy budget','Relay.copies_conserved, holders_keep_copies, handoffs_le',ck=>{for(let i=0;i<500;i++){const n=3+r(8),f=new Array(n).fill(0);f[0]=8;const held=new Array(n).fill(false);held[0]=true;let hand=0;for(let k=0;k<60;k++){const u=r(n),v=r(n);if(move(1,f,u,v)){hand++;held[v]=true;}ck(sum(f)===8);ck(f.every((x,j)=>!held[j]||x>=1));}ck(hand<=Math.floor((64-Math.floor(64/n))/2));}});
  group('32-bit registers never overflow','Machine.toNat_routeAidBV',ck=>{const M=4294967296;for(let i=0;i<3000;i++){const pick=()=>{const k=r(4);return k===0?r(64):k===1?(M-1-r(64)):k===2?R():r(1000);};const x=pick(),y=pick(),c=pick();const sub=(a,b)=>a>=b?((a-b)>>>0):0;const hgw=(x>=2&&y<=((x-2)>>>0))?(((x-y)>>>0)>>>1):0;const tw=Math.min(sub(x,c),hgw)>>>0;const exact=Math.min(Math.max(x-c,0),hg(x,y));ck(tw===exact);ck(y+exact<M);ck(((y+tw)>>>0)===y+exact);}});
  group('Checksum catches single changes (F9)','regSum_ne_of_single_change',ck=>{for(let i=0;i<2000;i++){const f=Array.from({length:8},()=>r(256)),cs=sum(f)%256,g=f.slice(),k=r(8);g[k]=(g[k]+1+r(255))%256;ck(sum(g)%256!==cs);const h=f.slice(),d=1+r(255);h[0]=(h[0]+d)%256;h[1]=(h[1]+256-d)%256;ck(sum(h)%256===cs);}});
  group('Sequence numbers across wrap-around','Relay.seqLt_of_lt, seqLt_asymm',ck=>{const lt=(a,b)=>a!==b&&((b-a+65536)%65536)<32768;for(let i=0;i<2000;i++){const a=r(1000000),g=1+r(32767);ck(lt(a%65536,(a+g)%65536));ck(!lt((a+g)%65536,a%65536));}ck(lt(65535,2)&&!lt(2,65535));});
  group('Minimal sanction (F7)','minimal_sanction_deters, below_minimal_sanction_pays',ck=>{for(let i=0;i<1000;i++){const B=1+r(20),S=r(60),rr=r(5),P=Math.max(S-rr*B,0);const gain=p=>(B+Math.max(S-p,0))-(1+rr)*B;ck(gain(P)<=0);if(P>0)ck(gain(P-1)>0);}});
  const total=out.reduce((a,g)=>a+g.cases,0),failed=out.reduce((a,g)=>a+g.failed,0);
  return{groups:out,total,failed,text:JSON.stringify(out)};
}
if(typeof module!=='undefined')module.exports={runChecks,fairShares};
