const experiment=require('./solver.js'),assert=require('node:assert/strict');
let n=0;
for(let a=1;a<=3;a++)for(let b=6;b<=8;b++){
 const lo=2+Math.abs(a-b+5), hi=2+Math.min(a+b-5,13-a-b);
 for(let p=4*(lo-1);p<=4*hi;p++){
  const {tour,path,X,d}=experiment(a,b,p);
  assert.equal(path.length,16);assert.equal(new Set(path).size,15);
  assert.equal(path[0],path.at(-1));
  assert.equal(tour,path.slice(1).reduce((s,j,i)=>s+d[path[i]][j]/4,0));
  assert.equal(X,18);
  if(p<4*lo)assert(tour<22);else assert.equal(tour,22);
  n++;
 }
}
console.log(n,'interactive settings passed')
