import fs from'node:fs';
type n=number;type s=string;type V=any;type B=n[];type F=(()=>V)&{b?:B};
let q=(e:s)=>({e}),EV=q('#VALUE!'),EN=q('#NUM!'),EA=q('#N/A'),ED=q('#DIV/0!'),EE=q('#NAME?'),
T=(v:V)=>(typeof v)[0],X=(e:V):never=>{throw e;},K=(v:V)=>v?.e?X(v):v,U=(x:n)=>Number.isFinite(x)?x:X(EN),
M=Math,E=Date.UTC(1899,11,30),D=864e5,OS=[['^'],['*','/'],['+','-'],['&'],['=','<>','<','>','<=','>=']],
NM=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/,
RF=/^\$?([A-Z])\$?([1-9]\d{0,2})(?::\$?([A-Z])\$?([1-9]\d{0,2}))?$/,
TK=/\d+(\.\d+)?|"([^"]|"")*"|\$?[A-Z]\$?\d{1,3}(:\$?[A-Z]\$?\d{1,3})?(?![\w.(])|[\w.]+|<>|<=|>=|\S/g,
N=(v:V):n=>v?.e?X(v):T(v)!=='s'?+v:(m=>m?m[2]?+m[1]/100:+m[1]:X(EV))(NM.exec(v)),
I=(v:V)=>M.trunc(N(v)),
S=(v:V):s=>T(v)==='s'?v:v===null?'':v?.e?X(v):T(v)==='b'?(v?'TRUE':'FALSE'):v===0?'0':''+ +v.toPrecision(15),
P=(v:V):V=>v?.e?X(v):T(v)!=='s'?!!v:(u=>u==='TRUE'?!0:u==='FALSE'?!1:X(EV))(v.toUpperCase()),
R=(v:V)=>T(v)==='n'?0:T(v)==='s'?1:2,
O=(a:V,b:V):n=>{if(a===b)return 0;let d=(v:V)=>T(v)==='n'?0:T(v)==='s'?'':!1;a===null&&(a=d(b));b===null&&(b=d(a));let x=R(a),y=R(b);return x!==y?(x<y?-1:1):(x===1&&(a=a.toLowerCase(),b=b.toLowerCase()),a<b?-1:a>b?1:0);},
L=(v:V,xs:V[],t:n,f=-1)=>{for(let i=0;i<xs.length;i++){let x=xs[i];if(x!==null&&!x.e&&R(x)===R(v)){let o=O(x,v);if(!t){if(!o)return i;}else if(t>0?o<=0:o>=0)f=i;else break;}}return f<0?X(EA):f;},
W=(o:s,l:F,r:F):V=>{if(o==='&')return S(l())+S(r());if(OS[4].includes(o)){let c=O(l(),r());return o==='='?!c:o==='<>'?!!c:o==='<'?c<0:o==='>'?c>0:o==='<='?c<=0:c>=0;}let a=N(l()),b=N(r());return U(o==='+'?a+b:o==='-'?a-b:o==='*'?a*b:o==='/'?(b?a/b:X(ED)):!a&&!b?X(EN):!a&&b<0?X(ED):a**b);};
function solve(text:s):s{
let C=new Map<n,V>(),J=new Map<n,n>(),Q:[n,s,F,B[]][]=[],
cc=(x:s)=>x.charCodeAt(0)-65,gc=(c:n,r:n):V=>C.get(c*1000+r)??null,
rv=(b:B):V[]=>{let o:V[]=[];for(let r=b[1];r<=b[3];r++)for(let c=b[0];c<=b[2];c++)o.push(gc(c,r));return o;},
at=(b:B,r:n,c:n)=>r<1||c<1?X(EV):r>b[3]-b[1]+1||c>b[2]-b[0]+1?X(q('#REF!')):K(gc(b[0]+c-1,b[1]+r-1)),
ds=(x:n)=>x>=61&&x<=2958465?x:X(EN),
cl=(f:s,a:F[]):V=>{
let z=a.length,x=(i:n)=>a[i](),ar=(lo:n,hi=lo)=>{if(z<lo||z>hi)X(EV);};
switch(f){
case'SUM':case'AVERAGE':case'MIN':case'MAX':{
let s=0,n=0,m=0,p=(v:n)=>{m=n++?(f[1]==='I'?M.min:M.max)(m,v):v;s+=v;};
for(let g of a)if(g.b)for(let v of rv(g.b)){if(T(K(v))==='n')p(v);}else p(N(g()));
return f[0]==='S'?U(s):f[0]==='A'?(n?U(s/n):X(ED)):m;}
case'COUNT':{let n=0;for(let g of a)if(g.b){for(let v of rv(g.b))if(T(v)==='n')n++;}else try{let v=g();if(v!==null){N(v);n++;}}catch{}return n;}
case'CONCAT':{let s='';for(let g of a)for(let v of g.b?rv(g.b):[g()])s+=S(v);return s;}
case'IF':{ar(2,3);return P(x(0))?x(1):a[2]?x(2):!1;}
case'VLOOKUP':{ar(3,4);let v=x(0)??X(EA),b=a[1].b??X(EV),c=I(x(2)),p=a[3]?+P(x(3)):1;at(b,1,c);return at(b,L(v,rv([b[0],b[1],b[0],b[3]]),p)+1,c);}
case'INDEX':{ar(2,3);let b=a[0].b??X(EV),r=I(x(1)),c=a[2]?I(x(2)):1;if(!a[2]&&b[1]===b[3]&&b[2]>b[0]){c=r;r=1;}return at(b,r,c);}
case'MATCH':{ar(2,3);let v=x(0)??X(EA),b=a[1].b??X(EV),t=a[2]?M.sign(I(x(2))):1;if(b[0]!==b[2]&&b[1]!==b[3])X(EA);return L(v,rv(b),t)+1;}
case'LEFT':case'RIGHT':{ar(1,2);let s=S(x(0)),n=a[1]?I(x(1)):1;return n<0?X(EV):f[0]==='L'?s.slice(0,n):n?s.slice(-n):'';}
case'LEN':{ar(1);return S(x(0)).length;}
case'DATE':{ar(3);let y=I(x(0));return ds(y<1900||y>9999?-1:M.round((Date.UTC(y,I(x(1))-1,I(x(2)))-E)/D));}
case'YEAR':case'MONTH':case'DAY':{ar(1);let d=new Date(E+ds(M.floor(N(x(0))))*D);return f[0]==='Y'?d.getUTCFullYear():f[0]==='M'?d.getUTCMonth()+1:d.getUTCDate();}
default:X(EE);
}},
pr=(src:s,d:B[],p=0):F=>{
let ts=src.match(TK)??[],pk=()=>ts[p]??'',nx=()=>ts[p++],lt=(v:V):F=>()=>v,
pm=():F=>{
let t=nx();if(!t)return()=>X(EV);
if(t==='('){let x=lv(4);nx();return x;}
if(t[0]==='"')return lt(t.slice(1,-1).replaceAll('""','"'));
if(/\d/.test(t[0]))return lt(+t);
let u=t.toUpperCase();
if(pk()==='('){let a:F[]=[];for(nx();pk()!==')';pk()===','&&nx())a.push(lv(4));nx();return()=>cl(u,a);}
if(u==='TRUE'||u==='FALSE')return lt(u==='TRUE');
let m=RF.exec(t);
if(m){let c1=cc(m[1]),r1=+m[2],c2=m[3]?cc(m[3]):c1,r2=m[4]?+m[4]:r1,b=[M.min(c1,c2),M.min(r1,r2),M.max(c1,c2),M.max(r1,r2)];d.push(b);return Object.assign(()=>m[3]?X(EV):K(gc(c1,r1)),{b});}
return()=>X(EE);
},
sg=():F=>pk()==='+'||pk()==='-'?(nx()==='+'?sg():(x=>()=>-N(x())||0)(sg())):pm(),
pc=():F=>{let x=sg();while(pk()==='%'){nx();let y=x;x=()=>N(y())/100;}return x;},
lv=(i:n):F=>{let g=()=>i?lv(i-1):pc(),x=g();while(OS[i].includes(pk())){let o=nx(),y=g(),l=x;x=()=>W(o,l,y);}return x;};
return lv(4);
};
for(let l of text.replace(/\r/g,'').split('\n'))if(l){
let[r,b]=l.split('\t'),k=cc(r)*1000+ +r.slice(1);
if(b[0]==='='){let d:B[]=[];J.set(k,Q.length);Q.push([k,r,pr(b.slice(1),d),d]);}
else C.set(k,b[0]==="'"?b.slice(1):b==='TRUE'?!0:b==='FALSE'?!1:/^-?\d+(\.\d+)?$/.test(b)?+b:b);
}
let G=Q.length,ix=new Int32Array(G),lw=new Int32Array(G),on=new Uint8Array(G),st:n[]=[],tm=0,
tar=(u:n)=>{
ix[u]=lw[u]=++tm;st.push(u);on[u]=1;let sf=0,
go=(v?:n)=>{if(v!=null){if(v===u)sf=1;else if(!ix[v]||on[v]){let t=ix[v]||(tar(v),lw[v]);if(t<lw[u])lw[u]=t;}}};
for(let[c1,r1,c2,r2]of Q[u][3])
if((c2-c1+1)*(r2-r1+1)<=G)for(let r=r1;r<=r2;r++)for(let c=c1;c<=c2;c++)go(J.get(c*1000+r));
else for(let j=0;j<G;j++){let k=Q[j][0],c=(k/1000)|0,r=k%1000;if(c>=c1&&c<=c2&&r>=r1&&r<=r2)go(j);}
if(lw[u]===ix[u]){
let c:n[]=[];for(let w=-1;w!==u;){on[w=st.pop()!]=0;c.push(w);}
if(c.length>1||sf)for(let w of c)C.set(Q[w][0],q('#CIRC!'));
else{let v:V;try{v=Q[u][2]()??0;}catch(x){v=x;}C.set(Q[u][0],v);}
}
};
for(let i=0;i<G;i++)if(!ix[i])tar(i);
return Q.map(([k,r])=>{let v=C.get(k),t=T(v);return`${r}\t${v?.e??(t==='n'?''+(v||0):t==='s'?JSON.stringify(v):v?'TRUE':'FALSE')}\n`;}).join('');
}
let{MAKEFUN_INPUT_DIR:ID='/input',MAKEFUN_OUTPUT_DIR:OD='/output'}=process.env;
for(let id of fs.readdirSync(ID).sort()){fs.mkdirSync(`${OD}/${id}`,{recursive:!0});fs.writeFileSync(`${OD}/${id}/values.txt`,solve(fs.readFileSync(`${ID}/${id}/workbook.txt`,'utf8')));}
