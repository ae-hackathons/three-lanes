'use strict';
// Distance units are quarters. Start from the upper metric, insert
// one undirected edge and take the exact shortest-path closure.
function experiment(a,b,price){
 const N=15, x=i=>i%5, lane=i=>Math.floor(i/5);
 const base=(i,j)=>lane(i)===lane(j)?Math.abs(x(i)-x(j)):2+Math.min(x(i)+x(j),8-x(i)-x(j));
 const d=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>Math.min(
  4*base(i,j),4*(base(i,a)+base(b,j))+price,4*(base(i,b)+base(a,j))+price)));
 const size=1<<(N-1), D=new Uint16Array(N*size), next=new Uint8Array(N*size);
 for(let i=0;i<N;i++) D[i]=d[i][0];
 for(let s=1;s<size;s++){
  for(let i=0;i<N;i++){
   if(i&&(s&(1<<(i-1))))continue;
   let best=65535;
   for(let bits=s;bits;bits&=bits-1){
    let bit=bits&-bits, j=32-Math.clz32(bit), cost=d[i][j]+D[(s-bit)*N+j];
    if(cost<best){best=cost;next[s*N+i]=j}
   }
   D[s*N+i]=best
  }
 }
 let s=size-1,i=0,path=[0];
 while(s){i=next[s*N+i];path.push(i);s-=1<<(i-1)}
 path.push(0);
 let X=0;
 for(i=0;i<N;i++)if(x(i)!==4)X+=d[i][i+1];
 for(const t of [0,4]) X+=(d[t][t+5]+d[t+5][t+10]+d[t+10][t])/2;
 return {tour:D[(size-1)*N]/4,path,X:X/4,d}
}
if(typeof module!=='undefined')module.exports=experiment;
