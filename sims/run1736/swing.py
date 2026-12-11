import numpy as np, json, datetime as dt
c=299792.458
# --- rotations (own matrices) ---
# galactic -> equatorial J2000: standard Hipparcos matrix (A_G' transposed), from memory
Ag=np.array([[-0.0548755604162154,-0.8734370902348850,-0.4838350155487132],
             [ 0.4941094278755837,-0.4448296299600112, 0.7469822444972189],
             [-0.8676661490190047,-0.1980763734312015, 0.4559837761750669]])  # equatorial -> galactic
G2E=Ag.T
eps=np.radians(23.4392911)
def Rx(a):
    ca,sa=np.cos(a),np.sin(a); return np.array([[1,0,0],[0,ca,sa],[0,-sa,ca]])
E2Ecl=Rx(eps)   # equatorial -> ecliptic (rotation about x by +eps, vector components)
def sph(l,b):
    l,b=np.radians(l),np.radians(b); return np.array([np.cos(b)*np.cos(l),np.cos(b)*np.sin(l),np.sin(b)])
def ang(v):
    return np.degrees(np.arctan2(v[1],v[0]))%360, np.degrees(np.arcsin(v[2]/np.linalg.norm(v)))
Vs=369.82
ug=sph(264.02,48.25); ueq=G2E@ug; ucl=E2Ecl@ueq
print("apex equatorial RA,Dec",ang(ueq)," ecliptic lon,lat",ang(ucl))
vsun_cl=Vs*ucl; vsun_eq=Vs*ueq
# --- Earth orbit ---
na=29.78; e=0.0167
J2000=dt.datetime(2000,1,1,12)
def earth_vel(date):
    d=(date-J2000).total_seconds()/86400; T=d/36525
    L=np.radians(100.46457166+0.985647358*d)         # mean longitude (mean-equinox drift ignored)
    varpi=np.radians(102.93768193+0.32327364*T)      # perihelion longitude of Earth's orbit
    M=(L-varpi)%(2*np.pi)
    E=M
    for _ in range(50): E=E-(E-e*np.sin(E)-M)/(1-e*np.cos(E))
    th=2*np.arctan2(np.sqrt(1+e)*np.sin(E/2),np.sqrt(1-e)*np.cos(E/2))
    # velocity in orbit frame (x to perihelion): na/sqrt(1-e^2)*(-sin th, cos th + e)
    f=na/np.sqrt(1-e*e)
    vx,vy=-f*np.sin(th),f*(np.cos(th)+e)
    cv,sv=np.cos(varpi),np.sin(varpi)
    return np.array([cv*vx-sv*vy,sv*vx+cv*vy,0.0]), (th+varpi)%(2*np.pi)
t0=dt.datetime(2027,1,1,0); N=365*24*4  # 15-min steps
ts=[t0+dt.timedelta(minutes=15*i) for i in range(N+1)]
V=np.array([np.linalg.norm(vsun_cl+earth_vel(t)[0]) for t in ts])
x=(V/c)**2/2       # beta^2/2
doy=np.arange(N+1)/96.0
imax,imin=np.argmax(V),np.argmin(V)
print("Vmax",V[imax],ts[imax],"Vmin",V[imin],ts[imin])
print("mean V",V[:-1].mean(),"rms",np.sqrt((V[:-1]**2).mean()))
print("x mean %.4e max %.4e min %.4e  half-range %.4e"%(x[:-1].mean(),x.max(),x.min(),(x.max()-x.min())/2))
# perihelion/ equinox dates
vv=np.array([earth_vel(t)[1] for t in ts])
# Fourier of x over the year (use a uniform sampling in time, phases from Jan 1 0h 2027)
X=x[:-1]; F=np.fft.rfft(X)/len(X)
four={}
for k in range(0,5):
    amp=abs(F[k])*(1 if k==0 else 2); ph=np.angle(F[k])
    # x = a0 + sum amp cos(2 pi k t/yr + ph); max at t=-ph/(2pi k) yr
    tmax=(-ph/(2*np.pi*k)*365)%(365/k) if k>0 else 0
    four[k]=(amp,tmax)
    print("harmonic",k,"amp %.4e"%amp,"first max at day-of-year (0=Jan1 00h)",tmax if k else "-")
# analytic checks
vs=vsun_cl; 
print("annual amp analytic  |Vs.u_perp|... num: x annual amp/ (x mean) =",four[1][0]/four[0][0])
# daily term
def daily(lat,lstep=1):
    # fix date at day of mean speed; scan local sidereal angle theta
    vrot=0.46509*np.cos(np.radians(lat))   # km/s (0.4651 at equator)
    th=np.linspace(0,2*np.pi,721)[:-1]
    # annual velocity at, e.g., 2027-03-21 (average over 4 dates for amplitude)
    out=[]
    for date in [dt.datetime(2027,3,20),dt.datetime(2027,6,21),dt.datetime(2027,9,22),dt.datetime(2027,12,13)]:
        ve_cl=vsun_cl+earth_vel(date)[0]; ve_eq=Rx(-eps)@ve_cl
        xs=[]
        for a in th:
            east=np.array([-np.sin(a),np.cos(a),0.0])
            v=ve_eq+vrot*east
            xs.append(np.dot(v,v)/c**2/2)
        xs=np.array(xs); F1=np.fft.rfft(xs)/len(xs)
        amp=2*abs(F1[1]); ph=np.angle(F1[1]); tmax=(-ph/(2*np.pi))*24  # sidereal hours of local max
        out.append((date.strftime("%m-%d"),amp,tmax%24,2*abs(F1[2]),xs.mean()))
    return vrot,out
dres={}
for name,lat in [("J-PARC Tokai",36.4),("PSI",47.5),("Fermilab",41.8)]:
    vr,out=daily(lat); dres[name]=out
    print(name,lat,"v_rot %.4f km/s"%vr)
    for o in out: print("   date %s  daily amp in beta^2/2 %.3e  max at LST %.2f h  2nd harm %.1e"%o[:4])
# --- Koide ---
a=np.sqrt(2.0)
def m(delta,j): return (1+a*np.cos(delta+2*np.pi*j/3))**2
def ratios(delta):
    me,mu,mt=m(delta,1),m(delta,2),m(delta,0)
    return me,mu,mt
d0=2/9
me,mu,mt=ratios(d0)
print("Koide at 2/9 masses/M: e %.6e mu %.6f tau %.6f ; mu/e %.6f tau/mu %.6f tau/e %.4f"%(me,mu,mt,mu/me,mt/mu,mt/me))
h=1e-6
def dln(f): return (np.log(f(d0+h))-np.log(f(d0-h)))/(2*h)
D={}
D['mu/e']=dln(lambda d:m(d,2)/m(d,1)); D['tau/mu']=dln(lambda d:m(d,0)/m(d,2)); D['tau/e']=dln(lambda d:m(d,0)/m(d,1))
print("d ln ratio / d delta",D)
# individual masses: fixed M (cases ii, iii) and electron-fixed (i)
Dm={ 'e':dln(lambda d:m(d,1)),'mu':dln(lambda d:m(d,2)),'tau':dln(lambda d:m(d,0))}
print("fixed M: d ln m_j/d delta",Dm)
Sum=lambda d:m(d,0)+m(d,1)+m(d,2); Ssq=lambda d:sum(1+a*np.cos(d+2*np.pi*j/3) for j in range(3))
print("sum m / M at 2/9 +-: ",Sum(d0),Sum(d0+.1),"sum sqrt",Ssq(d0),Ssq(d0+.1))
# laws
laws={'(a) (2/9)/gamma':lambda b2:d0/np.sqrt(1/(1-b2)),'(b) (2/9)sqrt(1-b2)':lambda b2:d0*np.sqrt(1-b2),'(c) (2/9)(1-b2)':lambda b2:d0*(1-b2)}
b2=2*x
res={}
for nm,f in laws.items():
    dl=f(b2); 
    out={}
    for key,fn in [('mu/e',lambda d:m(d,2)/m(d,1)),('tau/mu',lambda d:m(d,0)/m(d,2)),('tau/e',lambda d:m(d,0)/m(d,1))]:
        r=np.array([fn(d) for d in dl[::96]])   # daily sampling
        lr=np.log(r); mean=r.mean(); out[key]=dict(mean=float(mean),at_2_9=float(fn(d0)),half_range_ln=float((lr.max()-lr.min())/2),
              maxdate=int(np.argmax(r)),mindate=int(np.argmin(r)))
        # fixed M individual
    # individual masses held fixed M
    ind={}
    for j,nmj in [(1,'e'),(2,'mu'),(0,'tau')]:
        r=np.array([m(d,j) for d in dl[::96]]); ind[nmj]=float((np.log(r).max()-np.log(r).min())/2)
    out['fixedM_halfrange_ln']=ind
    res[nm]=out
    print(nm,json.dumps(out,indent=0))
# first-order swing: ln r = D * d0 * (-x) for law (a)
hr=(x.max()-x.min())/2
for k,v in D.items(): print("law(a) swing d ln",k,"= +-%.3e"%(v*d0*hr))
# date table
def d2s(i): return ts[i].strftime("%Y-%m-%d %H:%M")
print("max V",d2s(imax),"min V",d2s(imin))
# mean value of ratio at mean delta, and with measured shortfall
xm=x[:-1].mean()
print("mean x",xm,"delta mean",d0*(1-xm),"mu/e at that",m(d0*(1-xm),2)/m(d0*(1-xm),1))
# observables
r0=206.7682830; sens_hfs=-1+3/(r0+1)
nuH=4463.302e6
amp=hr*0+D['mu/e']*d0*hr
print("HFS sens dln nu/dln r",sens_hfs," amplitude Hz",abs(sens_hfs)*amp*nuH, " peak-to-peak",2*abs(sens_hfs)*amp*nuH)
print("1S2S sens",1/(1+r0))
print("lifetime swing (m_mu^-5)",5*amp, "g-2 R swing",amp)
json.dump(dict(apex_ecl=ang(ucl),Vmax=V[imax],Vmin=V[imin],tmax=d2s(imax),tmin=d2s(imin),x_mean=xm,x_max=x.max(),x_min=x.min(),
  fourier={k:v for k,v in four.items()},D=D,Dm=Dm,res=res,daily=dres,amp=amp),open('<local-path>','w'),indent=1,default=float)
