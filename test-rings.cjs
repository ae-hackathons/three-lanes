// Check the calculator on both sides of each switch point.
const fs=require('node:fs'),assert=require('node:assert/strict'),vm=require('node:vm');
const html=fs.readFileSync('rings.html','utf8'), controls={};
for (const m of html.matchAll(/id="([^"]+)"/g))controls[m[1]]={};
const {n,m,premium,ratio,opt,lp,ring,tie}=controls;
n.value=6;m.value=4;premium.value=100;
const document={getElementById:id=>controls[id],querySelectorAll:()=>[n,m,premium]};
vm.runInNewContext(html.split('<script>')[1].split('</script>')[0],{document});
let checks=0;
for(let i=3;i<=13;i++)for(const k of [2,3,4,7,11,32])for(const delta of [-1,0,1]){
 n.value=i;m.value=k;premium.value=100*(i*k+delta)/(i*k);
 premium.oninput();
 const a=i-2,b=i*k+delta,base=i*(2*k+4)*a,minimum=Math.min(base+2*(i-1)*b,base+i*b+i*k*a);
 assert.equal(+lp.textContent,+((base+i*b)/a).toFixed(3));
 assert.equal(+opt.textContent,+(minimum/a).toFixed(3));
 assert.equal(ratio.textContent,(minimum/(base+i*b)).toFixed(5));
 assert.equal(ring.innerHTML.match(/<circle/g).length,2*i*(k+1));
 tie.onclick();assert.equal(premium.value,100);
 checks++;
}
console.log(checks,'ring calculator settings passed');
