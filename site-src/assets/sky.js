// Tidal-sky widget, lifted from the current public page of the Relativity Atlas.
(()=>{
'use strict'
const $=id=>document.getElementById(id)
if(!$('snapshot'))return
const {PI,abs,sqrt,sin,cos,atan2,asin,hypot}=Math
const c=$('snapshot'),g=c.getContext('2d'),w=c.width,h=c.height,r=w*.485
const h0=.08/(3+sqrt(9-.08**2))
const readings={
 sky:['All directions','Tidal strength over the whole sky, with three sample screens.','The colour shows the strength of the transverse tide in every direction. Each of the three discs shows the positive and negative tidal axes at one sample direction, drawn in the screen basis of the spin frame at that direction, not in the compass directions of the map.'],
 I:['Petrov I','Four distinct zeros.','Four distinct directions have zero tide. Each ring marks one principal null direction.'],
 II:['Petrov II','One double zero and two simple zeros.','A double ring marks two principal directions that coincide. The other two stay distinct.'],
 D:['Petrov D','Two double zeros.','Two pairs coincide: two double zeros.']
}
const cache={}
function render(mode){
const type=mode==='sky'?'I':mode
const hNear=type==='I'?h0:0,hFar=type==='D'?0:h0
const point=(lon,lat)=>{
 const f=Math.sqrt(1+cos(lat)*cos(lon/2))
 return [w/2+r*cos(lat)*sin(lon/2)/f,h/2-r*.5*sin(lat)/f]
}
const p0=6*hNear/(1+hNear*hFar),p4=6*hFar/(1+hNear*hFar)
function tide(lon,lat){
 const x=cos(lat)*cos(lon),y=sin(lat),z=cos(lat)*sin(lon)
 const u=sqrt((1+z)/2),v=u>1e-8?x/(2*u):1,k=u>1e-8?y/(2*u):0
 const a=v*v-k*k, b=2*v*k
 return [p0*u**4+6*u*u*a+p4*(a*a-b*b),6*u*u*b+2*p4*a*b]
}
const amplitude=(lon,lat)=>hypot(...tide(lon,lat))
if(!cache[type]){
const pixels=g.createImageData(w,h),colors=[[9,30,39],[15,66,79],[31,111,118],[105,174,163],[238,218,139],[255,238,186]]
for(let j=0;j<h;j++)for(let i=0;i<w;i++){
 const x=(i+.5-w/2)/r,y=-(j+.5-h/2)/r*2
 if(x*x+y*y>1)continue
 const z=sqrt(1-(x*x+y*y)/2),lon=2*atan2(Math.SQRT2*z*x,2*z*z-1),lat=asin(Math.SQRT2*z*y)
 const t=Math.min(1,amplitude(lon,lat)/1.54)**.68*4.999,d=Math.floor(t),alpha=t-d
 for(let k=0;k<3;k++)pixels.data[4*(j*w+i)+k]=(1-alpha)*colors[d][k]+alpha*colors[d+1][k]
 pixels.data[4*(j*w+i)+3]=255
}
g.putImageData(pixels,0,0)
function line(fn){g.beginPath();for(let i=0;i<=240;i++)g.lineTo(...fn(i/240));g.stroke()}
g.lineWidth=1.35;g.strokeStyle='rgba(252,255,248,.26)'
for(let i=-6;i<=6;i++)line(t=>point(PI*i/6,(t-.5)*PI))
for(let i=-5;i<=5;i++)line(t=>point((t*2-1)*PI,PI*i/12))


cache[type]=g.getImageData(0,0,w,h)
}else g.putImageData(cache[type],0,0)
for(const [lon,y] of [[-.83,.65],[.28,-.48],[1.84,.72]]){
 const [x0,y0]=point(lon,y),[a,b]=tide(lon,y)
 if(hypot(a,b)<1e-7)continue
 g.save();g.translate(x0,y0);g.beginPath();g.arc(0,0,45,0,2*PI)
 g.fillStyle='rgba(3,30,42,.87)';g.fill();g.strokeStyle='#c2dfdb';g.lineWidth=2;g.stroke()
 g.rotate(-atan2(b,a)/2)
 for(let j=0;j<2;j++){
   g.lineWidth=j?3.5:5;g.strokeStyle=j?'#f9d99d':'#edfffc';g.setLineDash(j?[9,5]:[])
   g.beginPath();g.moveTo(-34,0);g.lineTo(34,0);g.stroke();g.rotate(PI/2)
 }
 g.restore()
}
if(mode!=='sky')for(const i of [-1,1]){
 const root=i===1?hNear:hFar,lat=2*Math.atan(sqrt(root)),lon=i*PI/2
 for(const y of root===0?[0]:[-lat,lat]){
   if(amplitude(lon,y)>1e-8)throw Error('sky marker')
   let p=point(lon,y)
   for(const radius of root===0?[13,23]:[13]){
    g.beginPath();g.arc(...p,radius,0,2*PI);g.strokeStyle='#ffdc8d';g.lineWidth=3.5;g.stroke()
   }
   g.beginPath();g.arc(...p,4.2,0,2*PI);g.fillStyle='white';g.fill()
 }
}
c.setAttribute('aria-label',readings[mode][1])
$('petrovName').textContent=readings[mode][0]
$('petrovText').textContent=readings[mode][2]
document.querySelectorAll('#weylValues span').forEach((el,i)=>el.textContent=String(+[p0,0,1,0,p4][i].toFixed(7)))
for(let button of document.querySelectorAll('[data-pattern]'))button.setAttribute('aria-pressed',String(button.dataset.pattern===mode))
}
for(let button of document.querySelectorAll('[data-pattern]'))button.addEventListener('click',()=>render(button.dataset.pattern))
render('D')
render('sky')
})()
