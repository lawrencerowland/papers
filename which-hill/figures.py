"""Regenerate the mathematical figures for Which hill are you on? with numpy and matplotlib."""
from pathlib import Path
import numpy as np
from matplotlib import pyplot as plt, font_manager as fm
from matplotlib.patches import Circle, Polygon, Rectangle
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.ticker import FixedLocator

ink, sea, rust, gray, edge = '#163645','#006960','#AA461D','#405D6B','#A8C8C5'
light, sun, blue='#D4EBE4','#FBE4CD','#33568A'
font='IBM Plex Sans' if any(t.name=='IBM Plex Sans' for t in fm.fontManager.ttflist) else 'DejaVu Sans'
plt.rcParams.update({'pdf.fonttype':42,'font.family':font,'font.size':11,'axes.labelcolor':gray,
 'axes.edgecolor':edge,'axes.linewidth':.7,'text.color':ink,'xtick.color':gray,'ytick.color':gray,
 'xtick.major.size':0,'ytick.major.size':0,'xtick.labelsize':9.6,'ytick.labelsize':9.6,
 'axes.spines.top':False,'axes.spines.right':False,'axes.titlepad':10,'axes.titlesize':11.9,
 'axes.titleweight':'bold','lines.solid_capstyle':'round','path.simplify':False})
OUT = Path("fig")
OUT.mkdir(exist_ok=True)
def save(fig,key):
    fig.savefig(OUT/(key+".pdf"),facecolor='white',dpi=220)
    plt.close(fig)
def t(ax,x,y,label,align='left',col=ink,size=10,weight='normal',**kw):
    return ax.text(x,y,label,ha=align,va='center',color=col,fontsize=size,fontweight=weight,**kw)
def S(y):
    w=np.clip(np.asarray(y,dtype=float),1e-8,1-1e-8)
    return 1/(1+np.exp(np.clip(1/w-1/(1-w),-700,700)))*(y>0)
def curve():
    fig,axs=plt.subplots(2,1,figsize=(7.4,3.70))
    fig.subplots_adjust(left=.115,right=.975,top=.885,bottom=.136,hspace=.64)
    r=np.linspace(.42,7.5,6800)
    for i,(ax,col,tint,s,u) in enumerate(zip(axs,[sea,rust],[light,sun],
            ['A    The ridge settles at the crossing','B    The ridge keeps changing sides'],[0,.05])):
        v=125*np.sin(u*1000/r)
        ax.set_xlim(0,7.65);ax.set_ylim(-207,207)
        ax.set_xticks(np.arange(8)); ax.set_yticks([-125,0,125])
        ax.grid(axis='y',lw=.6,color='#D2E0E1')
        ax.fill_between(r,v-62.5,v+62.5,color=tint,lw=0,zorder=2)
        ax.plot(r,v,color=col,lw=1.45,zorder=3)
        ax.axvline(0,color=ink,lw=2)
        if i==0:
            ax.fill_between([0,.43],-62.5,62.5,color=tint,lw=0,zorder=2)
            ax.plot([0,.5],[0,0],color=sea,lw=1.5)
            t(ax,7.53,136,'Centre line',align='right',col=sea,weight='bold')
            ax.tick_params(labelbottom=False)
        else:
            ax.axvspan(.01,.41,color='#FBF4E9',zorder=2)
            t(ax,.22,0,'…',align='center',col=rust,size=16,weight='bold')
            ax.set_xlabel('Distance from the joining line (metres)',fontsize=10,labelpad=3)
        ax.set_title(s,color=col,loc='left',pad=6)
    fig.text(.016,.535,'Sideways position (m)',rotation=90,va='center',ha='center',fontsize=10,color=gray)
    save(fig,'corridor')
def routes():
    fig,axs=plt.subplots(1,2,figsize=(7.4,2.12))
    fig.subplots_adjust(left=.031,right=.97,top=.778,bottom=.154,wspace=.19)
    for ax,y,title,c,shade,drop in zip(axs,[[100,80,90,80,100],[100,75,100]],
       ['The higher crossing','The smaller total descent'],[rust,sea],[sun,light],[30,25]):
        x=np.linspace(0,1,len(y))
        ax.axis('off');ax.set_xlim(-.066,1.066);ax.set_ylim(70,109)
        ax.fill_between(x,70,y,color=shade)
        ax.plot(x,y,lw=1.7,color=c)
        ax.plot(x,y,marker='o',ls='',markeredgecolor='white',markerfacecolor=c,markersize=6)
        for a,b in zip(x,y):
            t(ax,a,b+5,str(b),'center',c,11,'bold')
        t(ax,.5,117,title,'center',ink,12,'bold')
        t(ax,.5,65,'Lowest '+str(min(y))+' m     /     Downhill '+str(drop)+' m','center',gray,10.5)
    save(fig,'routes')
def spokes():
    fig,axs=plt.subplots(1,2,figsize=(7.4,3.35))
    fig.subplots_adjust(left=.016,right=.985,top=.876,bottom=.1,wspace=.17)
    for i,ax in enumerate(axs):
        ax.set_aspect('equal');ax.axis('off');ax.set(xlim=(-.42,.42),ylim=(-.425,.425))
        p,q=.345,.35
        # The right drawing enlarges the annular width, and keeps the same angle.
        a,b= (p,q) if not i else (.241,.364)
        ax.add_patch(Circle((0,0),b,fc='#F0F6F4',ec=edge,lw=.8))
        ax.add_patch(Circle((0,0),a,fc='white',ec=edge,lw=.8))
        ax.add_patch(Rectangle((0,-.1875),.015625,.375,fc=sun,ec=rust,lw=1))
        ax.plot([0],[-.08],marker='o',markersize=4,color=rust,zorder=5)
        r=np.linspace(p,q,1250); angle=-4*np.pi*S((r*r-p*p)/(q*q-p*p))
        R=a+(r-p)/(q-p)*(b-a)
        ax.plot(R*np.cos(angle),R*np.sin(angle),color=sea,lw=(1.35 if i else .8))
        ray=np.array([[0,-.08],[-.32,.30]])
        ax.plot(*ray.T,color=ink,lw=1)
        ax.annotate('',xy=(-.10,.03875),xytext=(-.32,.3),arrowprops=dict(arrowstyle='-|>',lw=1,color=ink))
        if i==0:
            ax.annotate('Hidden heights',xy=(.01,-.08),xytext=(.066,-.218),
                arrowprops=dict(arrowstyle='-',lw=.8,color=rust),color=rust,fontsize=10.2)
            t(ax,-.407,.38,'Incoming ray',col=ink,size=10)
        t(ax,0,.493,['A    The central 840 m','B    Annulus widened to show turns'][i],'center',ink,11.3,'bold')
        t(ax,0,-.451,['Inner radius 345 m, outer 350 m','High ridge in green'][i],'center',gray,10.4)
    save(fig,'screen')
def cuts():
    fig,axs=plt.subplots(1,2,figsize=(7.4,2.8))
    fig.subplots_adjust(left=.025,right=.965,top=.837,bottom=.098,wspace=.22)
    ax=axs[0];ax.axis('off')
    x=np.array([0,3.6,3.6,.45,.45,4]);y=np.array([0,0,1,1,2,2])
    ax.set(xlim=(-.38,4.38),ylim=(-.47,2.47))
    ax.plot(x,y,color=light,solid_joinstyle='round',lw=31)
    ax.plot(x,y,color=sea,lw=2)
    ax.plot([2,2],[-.45,2.45],color=ink,lw=.9,ls='--')
    ax.plot([2]*3,[0,1,2],'o',color=rust,ms=6,mec='white')
    for a,b,c in [(0,0,'P'),(4,2,'Q')]:t(ax,a,b,c,'center',ink,10,'bold',bbox={'fc':'white','ec':'none','pad':1})
    t(ax,2,-.59,'A transect crossed three times','center',gray,10)
    ax.set_title('A    Looking down',color=ink,loc='left')
    ax=axs[1]
    y=np.linspace(-.45,2.45,500)
    f=np.cos(2*np.pi*y)+.39
    ax.fill_between(y,f,0,where=f<0,interpolate=True,color=sun)
    ax.plot(y,f,color=sea,lw=1.8);ax.axhline(0,color=ink,ls='--',lw=.9)
    ax.plot([0,1,2],[1.39]*3,'o',markersize=6,color=rust,markeredgecolor='white')
    ax.set(xlim=(-.45,2.45),ylim=(-1.02,1.82));ax.axis('off')
    t(ax,.5,-.84,'Gap 1','center',rust,10);t(ax,1.5,-.84,'Gap 2','center',rust,10)
    t(ax,1,-1.13,'Height on that transect','center',gray,10)
    t(ax,-.43,.19,'t',col=ink,size=12)
    ax.set_title('B    Cutting across the folds',color=ink,loc='left')
    save(fig,'detour')
def switch():
    fig,axs=plt.subplots(1,3,figsize=(7.4,2.7))
    fig.subplots_adjust(left=.007,right=.99,top=.828,bottom=.103,wspace=.075)
    m=5
    z=np.exp(1j*(np.pi/4+np.arange(2*m)*np.pi/m))
    for ax,h in zip(axs,[1,3,5]):
        ax.set_aspect('equal');ax.set(xlim=(-1.27,1.27),ylim=(-1.27,1.27));ax.axis('off')
        ax.add_patch(Circle((0,0),1,ec=edge,fc='#F5F9F7',lw=1))
        for j in range(0,2*m,2):
            k=(h-j)%(2*m)
            ax.plot([z[j].real,z[k].real],[z[j].imag,z[k].imag],color=gray,lw=1)
        ax.scatter(z.real,z.imag,s=48,c=[sea,rust]*m,edgecolors='white',linewidth=1,zorder=4)
        ax.set_title('Angle '+str((90*h//m+135)%180)+'°',color=ink,pad=3)
    fig.text(.5,.045,'The same ten sites, paired in three of the five directions',ha='center',color=gray,fontsize=10.4)
    save(fig,'switch')
def dry_offset(y):
    # At the edge, W/(1-W) = 400*S(y/2)/(300*S(4y)+100*S(y)).
    # Solve log((1-S(v))/S(v))=q by the smaller quadratic root.
    def logS(z):
        return -np.logaddexp(0, 1/z-1/(1-z))
    q=np.logaddexp(np.log(300)+logS(4*y),np.log(100)+logS(y))-np.log(400)-logS(y/2)
    v=2/(q+2+np.sqrt(q*q+4))
    r=(1/16)*v/(1+np.sqrt(1-v))
    assert np.all(y/256 < r) and np.all(r <= 4*y)
    assert np.allclose(1/v-1/(1-v),q,rtol=1e-12)
    return r
def harmonic():
    fig,axs=plt.subplots(1,2,figsize=(7.4,2.82))
    fig.subplots_adjust(left=.085,right=.995,top=.83,bottom=.192,wspace=.39)
    ax=axs[0]
    n=np.arange(5000,5008)
    y=99.5/((n+.5)*np.pi)
    c=dry_offset(y)*100000
    sign=(-1)**n
    ax.barh(-n,sign*(40-c),height=.60,left=sign*c,color=sea)
    ax.axvline(0,color=gray,lw=.8,ls='--')
    ax.set(xlim=(-40,40),ylim=(-5007.7,-4999.3),yticks=-n,yticklabels=[str(i) for i in n],xticks=[-40,-20,0,20,40],xlabel="Lateral position (cm)")
    ax.set_title('A    Dry ground by row',loc='left')
    ax=axs[1]
    v=5000*2**np.arange(5)
    d=99.5*1000/np.pi*(1/(v+.5)-1/(2*v+.5))
    assert np.all(99.5*1000/(512*np.pi)>60)
    ax.barh(-np.arange(5),d,color=[blue]*5,height=.55)
    for j,b in enumerate(d):
        t(ax,b+.065,-j,f'{b:.2f} m',col=blue,size=9.4,weight='bold')
    ax.set(xlim=(0,4.32),ylim=(-4.55,.55),yticks=-np.arange(5),yticklabels=['5,000','10,000','20,000','40,000','80,000'],xticks=[],xlabel="Strip width from row N to 2N")
    ax.set_title('B    Each strip costs over 60 m',loc='left')
    save(fig,'harmonic')

def limits():
    fig,ax=plt.subplots(figsize=(7.4,2.15))
    fig.subplots_adjust(left=.005,right=.97,bottom=.03,top=.97)
    ax.set(xlim=(-53,126),ylim=(-.94,3.03))
    ax.axis('off')
    for x,s in [(0,'0'),(21.977501,'21.98'),(62.5,'62.5'),(125,'125 m')]:
        ax.plot([x,x],[-.36,2.31],color=edge,lw=.8,ls=(0,(2,2)),zorder=0)
        t(ax,x if x!=125 else x+1,-.62,s,'center' if x!=125 else 'right',gray,10.6)
    for i,label,stop,colour,closed in [(2,'400 m of descent',21.977501,rust,True),(1,'Finite dry length',62.5,blue,False),(0,'Continuous walk',62.5,sea,True)]:
        t(ax,-52,i,label,col=ink,size=10.6,weight='bold')
        ax.plot([0,125],[i,i],lw=5,color='#E6EEEF')
        ax.plot([0,stop],[i,i],lw=5,color=colour)
        ax.scatter([0],[i],s=55,c=colour,zorder=3)
        ax.scatter([stop],[i],s=80,facecolors=colour if closed else 'white',edgecolors=colour,linewidths=2,zorder=4)
    t(ax,-52,2.78,'What is possible',col=gray,size=10)
    t(ax,0,2.78,'Sideways swing of the crest',col=gray,size=10)
    for x,yes,txt in [(74,True,'included'),(101,False,'excluded')]:
        ax.scatter([x],[2.78],s=46,facecolors=ink if yes else 'white',edgecolors=ink,linewidths=1.5)
        t(ax,x+4,2.78,txt,col=gray,size=9.3)
    save(fig,'limits')
def prices():
    fig,ax=plt.subplots(figsize=(7.4,2.67))
    fig.subplots_adjust(left=.006,right=.99,bottom=.015,top=.985)
    ax.set(xlim=(-21,65),ylim=(-.57,4.24))
    ax.axis('off')
    t(ax,-21,3.92,'Turn numbers',col=gray,size=10,weight='bold')
    t(ax,0,3.92,'Sideways distance per strip',col=gray,size=10,weight='bold')
    for j,n in enumerate([2000,4000,8000,16000]):
        y=3-j
        lo=100000/2048;hi=np.ceil(5*100000/np.pi**2/n*10)/10
        t(ax,-21,y,f'{n:,}–{2*n-1:,}',size=10.3)
        for val,offset,col,txt in [(hi,+.163,sea,f'at most {hi:.1f} cm'),(lo,-.163,rust,'at least 48.8 cm')]:
            ax.barh([y+offset],[val],height=.20,color=col,align='center')
            t(ax,val+.92,y+offset,txt,col=col,size=9.8,weight='bold')
    ax.plot([0,0],[-.34,3.34],lw=.7,color=gray)
    save(fig,'prices')

def sixstrip():
    fig,ax=plt.subplots(figsize=(7.4,2.58))
    fig.subplots_adjust(left=.002,right=.987,bottom=.01,top=.98)
    ax.set(xlim=(95.38,100.04),ylim=(-1.04,5.04))
    ax.axis('off')
    c=99.32937
    for x,title,align,dx in [(97,'97','center',0),(98,'98','center',0),(99,'99','center',0),
                              (c,'u*','right',-.025),(99.5,'99.5','left',.025),(100,'100','center',0)]:
        ax.plot([x,x],[-.38,3.3],color=edge,lw=.7,ls=(0,(1.7,2.6)),zorder=0)
        t(ax,x+dx,-.705,title,align,gray,9.8)
    for i,l,lo,hi,col,cl,cr in [(3,'Continuous dry route',97,99.5,sea,True,True),
      (2,'Finite dry route',98,99.5,blue,True,False),
      (1,'Exact downhill budget',97,c,rust,True,True),
      (0,'Both on one route',98,c,ink,False,True)]:
        t(ax,95.42,i,l,col=ink,size=10.5,weight='bold')
        ax.plot([97,100],[i,i],color='#E6EEEF',lw=5)
        ax.plot([lo,hi],[i,i],color=col,lw=5)
        for x,inside in [(lo,cl),(hi,cr)]:
            ax.scatter([x],[i],s=75,linewidths=1.8,c=col if inside else 'white',edgecolors=col,zorder=5)
    t(ax,95.42,4.36,'Dial setting',col=gray,size=10.5)
    for x,s in [(97,'V'),(98,'VI'),(99,'I'),(99.4,'II'),(99.5,'III'),(100,'IV')]:
        dx=-.035 if x==99.4 else .033 if x==99.5 else 0
        t(ax,x+dx,4.36,s,'center',ink,10.5,weight='bold')
        ax.plot([x,x],[3.48,3.83],color=gray,lw=1.15)
    save(fig,'sixstrip')




# The untwisted, stationary hill. Work in final map coordinates.
def terrain(X,Y,wrapped=False):
    if wrapped:
        phase=4*np.pi*S((X*X+Y*Y-.345**2)/(.35**2-.345**2))
        c,s=np.cos(phase),np.sin(phase)
        X,Y=X*c-Y*s,X*s+Y*c
    x,y=Y,X
    tn=S((25/36)*(4-x*x))
    f=400+400*S(-y)-800*S(-y-1)-400*S(y/2)
    b=400*S(y/2)+300*S(4*y)+100*S(y)-800*S(y-1)
    U=1-256*(x-S(2*y-1))**2
    W=S(U)
    H=tn*(f*(1-S(-y)*(x+S(-2*y))**2/80)+b*W)
    # Avoid miscolouring the right-hand shallows by adding
    # minute increments to 400 in floating point.
    dry=H>=400
    m=(y>0)&(y<.15)&(tn==1)
    def logstep(t):
        r=t.clip(1e-200,1-1e-15)
        return np.where(t<=0,-np.inf,np.where(t>=1,0.,-np.logaddexp(0.,1/r-1/(1-r))))
    L=logstep(y[m]/2)+np.log(400)
    B=np.logaddexp(L,np.logaddexp(logstep(4*y[m])+np.log(300),logstep(y[m])+np.log(100)))
    dry[m]=B+logstep(U[m])>=L
    return H,dry

def relief(az=24,el=23,ve=1.24,water=400,res=2060,wrapped=False):
    # Orthographic visible-surface plot. Along each projected column,
    # sample depth towards the back, retaining only successive records.
    A,B=np.deg2rad([az,el]);c,s=np.cos(A),np.sin(A)
    ysin,ycos=np.sin(B),np.cos(B)*ve
    span=2*(abs(c)+abs(s))
    lo,hi=-span*ysin+water*.001*ycos,span*ysin+.8*ycos
    u=np.linspace(-span,span,res)
    v=np.linspace(-span-.01,span+.01,int(res*1.45))
    steps=(u[1]-u[0],v[1]-v[0])
    rows=int((hi-lo)/steps[0])
    pix=np.linspace(lo,hi,rows)
    surface=np.full((rows,res,3),255,dtype=np.uint8)
    ramp=LinearSegmentedColormap.from_list('moor',
        [(0.,'#619F96'),(.48,'#347465'),(.56,'#267464'),(.79,'#7C9C66'),(.945,'#C8B180'),(1.,'#ECD8A4')],512)
    for start in range(0,res,70):
        uu=u[start:start+70,None]; vv=v[None,:]
        X,Y=c*uu-s*vv,s*uu+c*vv
        ins=(np.maximum(abs(X),abs(Y))<=2)
        heights,dry=terrain(X,Y,wrapped)
        H=np.maximum(water,heights)
        if len(uu)>1:gu,gv=np.gradient(H*.001*ve,*steps)
        else:gu,gv=np.zeros_like(H),np.gradient(H*.001*ve,steps[1],axis=1)
        light=(.46*gu + .39*gv + .8)/np.sqrt(1+gu*gu+gv*gv)
        shade=.57+.53*light
        cols=ramp(H/800)[:,:,:3]*shade[...,None]
        # Draw contours after projection.
        cols=(cols*.95+.045).clip(0,1)
        if water:
            submerged=~dry if water==400 else heights<water
            tint=np.clip((water-heights)/400,0,1)**.52
            sea=(np.array([.55,.77,.78])+tint[...,None]*np.array([.29,.15,.16]))
            cols[submerged]=sea[submerged]
        yf=ysin*vv+H*.001*ycos
        for j in range(len(uu)):
            ids=np.flatnonzero(ins[j])
            if len(ids)<2:continue
            proj=np.maximum.accumulate(yf[j,ids])
            h0,h1=np.searchsorted(pix,[proj[0],proj[-1]])
            visible=ids[np.searchsorted(proj,pix[h0:h1])]
            pre=np.maximum(ids[0],visible-1)
            frac=((pix[h0:h1]-yf[j,pre])/np.maximum(1e-14,yf[j,visible]-yf[j,pre])).clip(0.,1.)
            cs=(1-frac[:,None])*cols[j,pre]+frac[:,None]*cols[j,visible]
            hs=(1-frac)*H[j,pre]+frac*H[j,visible]
            if water:
                rim=submerged[j,pre]&(~submerged[j,visible])
                cs[rim]=cols[j,visible[rim]]
            cn=np.abs((hs+25)%50-25)
            if len(hs)>2:
                line=np.clip(1-cn/np.maximum(.55,np.minimum(3.0,1.3*np.abs(np.gradient(hs)))),0,1)
                cs*=1-(.25*line*(hs>water+5)*(hs<778))[:,None]
            surface[h0:h1,start+j,:]=(255*cs).astype(np.uint8)
    def coords(x,y,z):return (x*c+y*s,(-x*s+y*c)*ysin+.001*z*ycos)
    return surface,(-span,span,lo,hi),coords

def overview(**kw):
    pic,box,coords=relief(**kw)
    fig,ax=plt.subplots(figsize=(7.4,3.33))
    fig.subplots_adjust(left=.003,right=.997,bottom=.006,top=.992)
    ax.imshow(pic,origin='lower',extent=box,interpolation='antialiased')
    ax.axis('off')
    ax.set(xlim=(box[0]-.02,box[1]+.02),ylim=(box[2]-.015,box[3]+.04))
    for name,x,y,z,caption,dx,dy,col in [
        ('P',-1,-1,800,'800 m',-.38,.65,ink),
        ('Q',1,1,800,'800 m',.48,.52,ink),
        ('',0,0,400,'400 m',.19,-.64,rust)]:
        h,l=coords(x,y,z)
        ax.plot([h,h,h+dx],[l,l+dy,l+dy],lw=.94,color=col,zorder=4)
        ax.scatter([h],[l],s=31,c=col,edgecolor='white',lw=1.1,zorder=5)
        t(ax,h+dx+np.sign(dx)*.06,l+dy,(name+'   '+caption).strip(),'right' if dx<0 else 'left',col,10.8,'bold')
    save(fig,'island')



def window_proof():
    fig,ax=plt.subplots(figsize=(7.4,2.86))
    fig.subplots_adjust(left=.103,right=.97,bottom=.198,top=.857)
    # A genuine frame of the movie with u(t)=98.
    r=1000/(2*np.pi*110-np.arcsin(1/3))
    X=np.geomspace(.050,2*r,3400)
    c=62.5*S(S(2-X/r))*np.sin(np.sqrt(1000/X))
    ax.set_xlim(-.72,5.43);ax.set_ylim(-146,146)
    ax.set_xticks([-0.5,0,1,2,3,4,5],['−0.5','0','1','2','3','4','5'])
    ax.set_yticks([-125,-62.5,0,62.5,125])
    ax.set_xlabel('Distance along the map from the join (metres)',fontsize=10,labelpad=4)
    ax.set_ylabel('Across the ridge (m)',fontsize=10,labelpad=2)
    ax.axvspan(0,2*r,color='#FAEDDD')
    ax.axvspan(-.72,0,color='#F3F7F6')
    ax.fill_between([2*r,5.44],-62.5,62.5,color=light)
    ax.fill_between(X,c-62.5,c+62.5,color='#F8CFB4')
    ax.plot([0,5.44],[0,0],lw=1.55,ls=(0,(3,3)),color=sea)
    ax.plot(X,c,lw=1.48,color=rust)
    for x in [0,3,5]:
        ax.axvline(x,lw=1.6,color=ink)
        ax.scatter([x],[146],s=24,clip_on=False,zorder=6,c=ink)
    t(ax,0,174,'Survey',align='center',size=10,weight='bold')
    t(ax,3,174,'Survey',align='center',size=10,weight='bold')
    t(ax,5,174,'Survey',align='center',size=10,weight='bold')
    t(ax,r,174,'Possible change',align='center',col=rust,weight='bold')
    t(ax,4,87,'Same heights',align='center',col=sea,weight='bold')
    ax.spines['bottom'].set_position(('outward',3))
    save(fig,'window')



def scale_plot():
    fig,ax=plt.subplots(figsize=(7.4,2.12))
    fig.subplots_adjust(left=.099,right=.977,top=.85,bottom=.302)
    ax.set(xlim=(-.04,3.75),ylim=(.58,4.28))
    ax.set_xticks([0,1,2,3],labels=['1','64','4,096','262,144'])
    ax.set_yticks([1,2,3,4],labels=['1','2','4','8'])
    ax.set_xlabel('Factor by which log(1/ε) has grown',labelpad=5,fontsize=10)
    ax.grid(axis='y',alpha=.65,color=edge,lw=.55)
    ax.grid(axis='x',alpha=.65,color=edge,lw=.55)
    t(ax,0,4.88,'Factor multiplying the length scale',size=10,weight='bold')
    x=np.linspace(0,3.17,635)
    ax.plot(x,1+x,c=sea,lw=3,zorder=4)
    ax.plot(x,np.minimum(1+x,2),c=rust,lw=2,ls=(0,(4,2)),zorder=5)
    ax.scatter([1],[2],s=38,c=rust,zorder=6)
    t(ax,2.0,3.7,'Hill VI',col=sea,weight='bold',align='right',size=10.5)
    t(ax,2.25,2.42,'A slightly smaller swing',col=rust,weight='bold',size=10.5)
    t(ax,2.25,1.55,'The scale stops growing here.',col=rust,size=10)
    save(fig,"scale")



def pin_plot():
    fig,ax=plt.subplots(figsize=(7.4,2.37))
    fig.subplots_adjust(left=.08,right=.933,top=.823,bottom=.202)
    row=(17*np.pi/6)**(-2)
    trim=1-S(128*row-1)
    ridge=400*S(row/2)+300*S(4*row)+100*S(row)
    def P(u): return S(1-(3/8+trim*S(99-u)/2)**2)
    def nm(u): return (P(u)-P(98))*ridge*1e9
    u=np.linspace(98,99,600)
    ax.set_xlim(97.985,99.018);ax.set_ylim(-6,175)
    ax.set_xticks([98,98.1,98.25,98.5,98.75,99],labels=['98','98.1','98.25','98.5','98.75','99'])
    ax.set_yticks([0,50,100,150]);ax.grid(axis='y',color=edge,lw=.6)
    t(ax,97.998,201,'Extra height at the marker in nanometres',weight='bold',size=10)
    t(ax,99.001,201,'Setting 98 to 99',align='right',size=10,col=gray)
    ax.plot(u,nm(u),lw=2.8,c=sea)
    ax.fill_between(u,0,nm(u),color=light,alpha=.6)
    for v,off,oy,al in [(98.1,.0,24,'center'), (98.5,-.02,17,'right'),(99,-.01,-27,'right')]:
        value=nm(v)
        ax.scatter(v,value,s=26,c=ink,zorder=4)
        t(ax,v+off,value+oy,('%0.3f' if v==98.1 else '%0.1f')%value+' nm',col=ink,align=al,weight='bold')
    save(fig,"marker")



def marks_plot():
    fig,ax=plt.subplots(figsize=(7.4,2.38))
    fig.subplots_adjust(left=.064,right=.954,top=.79,bottom=.264)
    Y=np.linspace(-131,126,1200)
    ax.set_xlim(-133,132);ax.set_ylim(-.05,1.09)
    ax.set_xticks([-125,-62.5,0,62.5,125])
    ax.set_yticks([0,1],['0','1'])
    ax.set_xlabel('Position across the ridge (metres)',fontsize=10,labelpad=5)
    t(ax,-132,1.36,'Fraction of the bump',weight='bold')
    t(ax,130,1.36,'Two possible crest positions, four fixed spots',align='right',col=gray)
    for y in [-125,-62.5,0,62.5]:
        ax.axvline(y,color=ink,lw=.8,alpha=.52)
        ax.scatter(y,1.09,s=18,c=ink,clip_on=False)
    for h,col in [(-25,rust),(25,sea)]:
        w=lambda y:S(1-((y-h)/62.5)**2)
        ax.plot(Y,w(Y),lw=2.3,c=col)
        t(ax,h*1.52,.48,("−" if h<0 else "+")+"25 m",align="center",col=col,size=10,weight="bold")
        for y in [-125,-62.5,0,62.5]:
            if w(y)>0: ax.scatter([y],[w(y)],s=32,c=col,zorder=4)
    ax.scatter([0],[w(0)],s=34,c=ink,zorder=5)
    save(fig,'marks')



def separation_plot():
    # The first query has response at the exact centre for all
    # 56 candidates by sin(n*pi)=0. Use the reduced phase for
    # the second. A trigonometric library need not return exact zero.
    j=np.arange(1,57)
    u=99+j/56
    a=125*S(u-99)*np.sin(.005*u)
    fig,ax=plt.subplots(figsize=(7.4,3.28))
    fig.subplots_adjust(left=.08,right=.962,bottom=.19,top=.76)
    ax.set(xlim=(.5,56.5),ylim=(-3.8,67))
    ax.set_xticks([1,14,28,42,56])
    ax.set_yticks([0,20,40,60])
    ax.set_xlabel('Candidate number, in order of dial setting',labelpad=5,fontsize=10)
    for y0 in [20,40,60]:
        ax.axhline(y0,color=edge,ls=(0,(1,3)),lw=.75)
    for j0,c,label in [(9.5,sea,'I'),(23,blue,'II'),(28,rust,'III'),(42.5,gray,'IV')]:
        lo,hi={'I':(.5,18.5),'II':(18.5,27.5),'III':(27.5,28.5),'IV':(28.5,56.5)}[label]
        ax.plot([lo+.2,hi-.2],[73.5,73.5],lw=2.6,c=c,clip_on=False)
        t(ax,j0,80.7,label,'center',c,10,'bold')
    t(ax,.5,91,'Distance from the crest in metres',weight='bold')
    t(ax,56.5,91,'Walking answers on page 2',align='right',col=gray)
    ax.scatter(j,np.zeros_like(a),s=29,facecolors='white',edgecolors=sea,lw=.95,zorder=2)
    ax.scatter(j,a,s=8,c=rust,linewidth=0,zorder=4)
    ax.plot(j,a,lw=1,c=rust,alpha=.56,zorder=3)
    t(ax,2,33,'Second stop',col=rust,size=10,weight='bold')
    t(ax,2,24,'5.683944 m from the join',col=gray,size=9.7)
    ax.plot([14,18,22],[32,32,a[21]],color=rust,lw=.8)
    t(ax,54,18,'First stop',align='right',col=sea,size=10,weight='bold')
    t(ax,54,10,'5.684105 m from the join',align='right',col=gray,size=9.7)
    ax.plot([33,30,30],[16,16,1],c=sea,lw=.8)
    ax.scatter([28],[a[27]],s=47,facecolors='white',edgecolors=rust,lw=1.5,zorder=5)
    t(ax,30,29.3,'99.5',col=rust,size=9.8,weight='bold')
    save(fig,'separation')



def common_plot():
    X=np.linspace(.44,2.55,1500)
    v=np.sin(np.sqrt(1000/X))
    path=4*X*v
    safe=62.5-4*X
    fig,axs=plt.subplots(1,3,figsize=(7.4,2.86),sharey=True)
    fig.subplots_adjust(left=.085,right=.982,bottom=.23,top=.815,wspace=.13)
    for n,(title,ax) in enumerate(zip(['I   ·   98.5','VI   ·   98','II   ·   99.4'],axs)):
        ax.set_title(title,fontsize=11.5,color=ink)
        ax.set(ylim=(-127,127),xlim=(X[0],X[-1]))
        ax.set_xticks([.5,1.5,2.5])
        ax.set_yticks([-100,-50,0,50,100])
        ax.grid(axis='y',color=edge,lw=.6,ls=(0,(1,3)),zorder=-2)
        if n<2:
            a=v*[31.25,62.5][n]
            ax.fill_between(X,a-safe,a+safe,color=light)
            ax.plot(X,a,lw=1.6,c=sea)
        else:
            limit=125*S(.4)
            ax.fill_between(X,limit-safe,safe-limit,color=light)
            ax.plot(X,X*0+limit,lw=1.35,color=sea,ls=(0,(3,2)))
            ax.plot(X,X*0-limit,lw=1.35,color=sea,ls=(0,(3,2)))
            t(ax,1.47,79,'Crest ranges between','center',sea,9.2)
            t(ax,1.47,57,'the dashed lines','center',sea,9.2)
        ax.plot(X,path,c=rust,lw=2.1,zorder=5)
        ax.spines['left'].set_visible(n==0)
    axs[0].set_ylabel('Sideways position (m)',labelpad=4,fontsize=10)
    axs[1].set_xlabel('Distance along the map from the join (m)',labelpad=5,fontsize=10)
    save(fig,'common')



def overlap_data():
    pi=np.pi
    K=(1.5+2*160)*pi
    ra=np.arcsin(2/3)+8*pi; rb=ra+4*pi
    x=1.5/(2*K-ra)
    def effective(U,turn):
        r=np.arcsin((U-98.5)/1.5)+turn*2*pi
        return 99+(U-99)*S(2-x*(2*K-r))
    target=(effective(99.5,4)+effective(99.5,6))/2
    def root(turn):
        l,h=99.47,99.53
        for _ in range(60):
            m=(l+h)/2
            if effective(m,turn)<target:l=m
            else:h=m
        return (l+h)/2
    return K,x,ra,rb,effective,target,root(4),root(6)

def overlap_plot():
    K,x,ra,rb,eff,z,s,r=overlap_data()
    fig,ax=plt.subplots(figsize=(7.4,2.92))
    fig.subplots_adjust(left=.19,right=.931,bottom=.23,top=.83)
    us=np.linspace(99.47,99.53,800)
    ax.set_xlim(us[0],us[-1]);ax.set_ylim(99.233,99.276)
    ax.set_xticks([99.47,99.48,99.49,99.50,99.51,99.52,99.53])
    ax.set_xticklabels(['99.47','99.48','99.49','99.50','99.51','99.52','99.53'])
    ax.set_yticks([99.24,z,99.27]);ax.set_yticklabels(['99.240',f'{z:.5f}','99.270'])
    ax.axvspan(99.47,99.5,color=light,alpha=.50)
    ax.axvspan(99.5,99.53,color=sun,alpha=.52)
    ax.axvline(99.5,color=gray,lw=.8,ls=(0,(4,3)))
    ax.axhline(z,color=ink,lw=1,ls=(0,(3,2)))
    ax.set_xlabel('Actual dial setting',fontsize=10,labelpad=4)
    ax.set_ylabel('Setting used on this column',fontsize=9.8,labelpad=1.8)
    t(ax,99.485,99.283,'Finite dry walk','center',sea,10.5,'bold')
    t(ax,99.515,99.283,'No dry walk','center',rust,10.5,'bold')
    for turn,c,U in [(4,rust,s),(6,sea,r)]:
        ax.plot(us,eff(us,turn),c=c,lw=2)
        ax.plot([U,U],[99.233,z],c=c,ls=(0,(2,3)),lw=.92)
        ax.scatter([U],[z],s=56,edgecolors='white',lw=1.3,c=c,zorder=6)
    t(ax,99.472,99.270,'Later frame',col=sea,size=10,weight='bold')
    t(ax,99.528,99.241,'Earlier frame','right',rust,10,'bold')
    ax.spines['right'].set_visible(False)
    save(fig,'overlap')



def marked_values(u):
    k=25*np.pi**2
    delta=np.pi/199
    shifts=2*S(u-99)*np.sin(np.array([k,k+delta,k-delta])*u)
    return shifts, S(1-shifts**2)

def add_plot():
    # Heights are normalised separately. At the critical dial the
    # two phases differ by a quarter turn, so impose the exact identity.
    shifts,h=marked_values(99.5)
    shifts[1]=-np.sqrt(1-shifts[0]**2)
    h[1]=1-h[0]
    fig,axs=plt.subplots(1,2,figsize=(7.4,2.72))
    fig.subplots_adjust(left=.063,right=.975,top=.81,bottom=.245,wspace=.225)
    for i,(ax,x0,height,site,colour) in enumerate(zip(axs,shifts,h,[4.05284735,4.05258805],[sea,blue])):
        ax.set(xlim=(-120,120),ylim=(-.028,1.13))
        ax.spines['left'].set_visible(False)
        ax.spines['bottom'].set_visible(False)
        ax.set_xticks([-100,0,100])
        ax.set_yticks([])
        ax.axhline(0,c=gray,lw=.85)
        ax.axhline(1,c=edge,lw=.8,ls=(0,(2,3)))
        x=np.linspace(-120,120,2401)
        y=S(1-(x/62.5-x0)**2)
        ax.fill_between(x,y,color=[light,'#d9e2f3'][i])
        ax.plot(x,y,color=colour,lw=1.65)
        ax.plot([0,0],[0,height],c=rust,lw=2.6)
        ax.scatter([0],[height],s=53,c=rust,ec='white',lw=.9,zorder=6)
        s=-1 if i==0 else 1
        ax.plot([s*6,s*29],[height,height],c=rust,lw=.75)
        ax.scatter([62.5*x0],[1],s=25,c=colour,lw=0,zorder=5)
        t(ax,s*34,height,f'{height*100:.1f}%',('right' if i==0 else 'left'),rust,11,'bold')
        t(ax,-120,1.31,'Spot '+('A' if i==0 else 'B'),col=colour,size=11,weight='bold')
        t(ax,120,1.31,f'{site:.6f} m along','right',gray,10)
        t(ax,s*113,.895,'Crest',('left' if i==0 else 'right'),gray,9.5)
        t(ax,s*113,.094,'Base',('left' if i==0 else 'right'),gray,9.5)
        ax.set_xlabel('Across the ridge in metres',labelpad=3.5,fontsize=10)
    save(fig,'add')

def quadrant_plot():
    fig,axs=plt.subplots(1,2,figsize=(7.4,3.24))
    fig.subplots_adjust(left=.080,right=.978,bottom=.187,top=.827,wspace=.23)
    x=np.linspace(0,1,1101)
    for i,ax in enumerate(axs):
        ax.set_aspect('equal',anchor='C')
        ax.set_xlim(-.035,1.04);ax.set_ylim(-.035,1.04)
        ax.set_xticks([0,.5,1],['0','½','1'] if i==0 else ['0%','50%','100%'])
        ax.set_yticks([0,.5,1],['0','½','1'] if i==0 else ['0%','50%','100%'])
        ax.set_xlabel('Spot A',fontsize=10,labelpad=2.4)
        ax.set_ylabel('Spot B',fontsize=10,labelpad=0)
        ground=np.sqrt(1-x*x) if i==0 else 1-x
        ax.fill_between(x,ground,i,color=light)
        ax.fill_between(x,ground,1-i,color=sun,alpha=.86)
        ax.plot(x,ground,c=sea,lw=1.25)
        t(ax,.5,1.19,('Sideways distance' if i==0 else 'Height above the base'),'center',ink,11,'bold')
        ax.scatter([0,1],[1,0],s=34,c='white',ec=rust,lw=1.35,zorder=10,clip_on=False)
        for j,setting in enumerate([99.4,99.5,99.545]):
            s,h=marked_values(setting)
            v=(np.abs(s) if i==0 else h)
            a,b=v[0],v[1]
            col=[sea,blue,rust][j]
            ax.scatter([a],[b],s=54,c=col,ec='white',lw=1,zorder=9,clip_on=False)
            dx,dy=[[(.00,-.10),(-.143,-.07),(-.078,.085)],
                   [(-.20,.015),(.17,.02),(.197,.005)]][i][j]
            t(ax,a+dx,b+dy,str(setting),'center',col,9.7,'bold')
        if i==0:
            t(ax,.54,.16,'Dry route','center',sea,9.7)
        else:
            t(ax,.665,.64,'Dry route','center',sea,9.7)
            t(ax,.565,.222,'Blocked','center',rust,9.7)
    save(fig,'quadrant')



def error_plot():
    # Absolute tolerance, evaluated in log space. The first two
    # terms indexed by m are from the proven normalised cushion.
    k=(5*np.pi)**2+np.pi/199
    x=1/k
    b=400*S(x/2)+300*S(4*x)+100*S(x)
    def log10budget(m):
        j=m/4
        return np.log10(b*j/8)-np.logaddexp(0.,1/j-1/(1-j))/np.log(10)
    fig,ax=plt.subplots(figsize=(7.4,2.44))
    fig.subplots_adjust(left=.10,right=.957,bottom=.26,top=.795)
    m=np.linspace(.05,.5,2048)
    ax.set(xlim=(.046,.51),ylim=(-64,-22))
    ax.grid(axis='y',ls=(0,(1,3)),lw=.75,c=edge)
    ax.set_yticks([-60,-50,-40,-30,-24])
    ax.set_xticks([.05,.1,.2,.3,.4,.5],['0.05','0.1','0.2','0.3','0.4','0.5'])
    ax.set_xlabel('Known gap on the dry side of the dial',fontsize=10,labelpad=5)
    ax.plot(m,log10budget(m),c=sea,lw=2.1)
    ax.axhline(np.log10(b),color=rust,ls=(0,(3,3)),lw=1)
    t(ax,.046,-13,'Power of ten in metres',weight='bold')
    t(ax,.51,-13,'Height of the ridge at B','right',rust,10,'bold')
    for x0 in [.05,.1,.25,.5]:
        y0=log10budget(x0)
        ax.scatter([x0],[y0],s=38,c=sea,lw=1,ec='white',zorder=4)
    t(ax,.203,-51.5,'Guaranteed error allowance',col=sea,size=10,weight='bold')
    ax.plot([.193,.16,.16],[-51.5,-51.5,log10budget(.16)-1.5],color=sea,lw=.8)
    save(fig,'error')


def pair_picture():
    # Cross-sections of two allowed frames. The 50π section has
    # sin(50πu)=0 exactly at both rational dials.
    fig,axs=plt.subplots(3,1,figsize=(7.4,3.76))
    fig.subplots_adjust(left=.23,right=.983,top=.867,bottom=.152,hspace=.35)
    for i,(ax,n,title) in enumerate(zip(axs,[43,44,50],['Supplied spot','First reply','Further column'])):
        ax.set(xlim=(-90,207),ylim=(-.11,1.14),yticks=[])
        ax.set_xticks([-62.5,0,50,100,150,200])
        ax.spines[['left','bottom']].set_visible(False)
        ax.tick_params(axis='x',pad=4,labelbottom=i==2)
        ax.axhline(0,c=gray,lw=.7)
        ax.axvline(0,c=gray,lw=1,ls=(0,(3,2)))
        ax.text(-.288,.73,title,c=ink,fontsize=10.5,fontweight='bold',ha='left',va='center',transform=ax.transAxes)
        ax.text(-.288,.32,f'{1000/(n*np.pi):.3f} m along',c=gray,fontsize=9.4,ha='left',va='center',transform=ax.transAxes)
        xs=np.linspace(-90,207,2500)
        for u,col,ls,weight in [(99.92,sea,'solid',1.8),(99.96,rust,(0,(4,2.4)),1.6)]:
            shift=125*S(u-99)*np.sin(n*np.pi*u) if i<2 else 0.
            ys=S(1-((xs-shift)/62.5)**2)
            ax.fill_between(xs,ys,color=col,alpha=.10)
            ax.plot(xs,ys,c=col,lw=weight,ls=ls)
        ax.scatter([0],[1 if i==2 else 0],s=46,color=ink,edgecolor='white',linewidth=.95,zorder=7)
        if i==2:
            t(ax,78,.52,'Every height agrees',col=gray,size=10,weight='bold')
        if i==1:
            ax.plot([50,50],[0,.8332272],color=blue,lw=1.5)
            ax.scatter([50,50],[0,.8332272],s=40,color=blue,edgecolor='white',linewidth=.9,zorder=7)
            t(ax,43,.79,'Try here',align='right',col=blue,size=9.7,weight='bold')
    axs[-1].set_xlabel('Sideways position (metres)',labelpad=6,fontsize=10)
    fig.text(.017,.952,'Dial',color=gray,fontsize=10,va='center',ha='left')
    for x,col,s,ls in [(0.087,sea,'99.92','solid'),(.245,rust,'99.96',(0,(4,2.4)))]:
        from matplotlib.lines import Line2D
        fig.add_artist(Line2D([x,x+.055],[.952,.952],color=col,lw=2,ls=ls,transform=fig.transFigure))
        fig.text(x+.068,.952,s,color=col,weight='bold',va='center',fontsize=10)
    fig.text(.98,.952,'Rise above the local base, magnified',color=gray,va='center',fontsize=9.7,ha='right')
    save(fig,'blind_column')

def hidden_slices():
    # The parameters need not be commensurable. The arc lengths
    # and the two independent phase scales are the point of the plot.
    fig,ax=plt.subplots(figsize=(7.4,2.4))
    fig.subplots_adjust(left=.255,right=.977,top=.82,bottom=.19)
    ax.set(xlim=(-.03,1.03),ylim=(-.68,2.68),yticks=[])
    ax.set_xticks([0,.25,.5,.75,1],['0','¼','½','¾','1'])
    for spine in ax.spines.values():spine.set_visible(False)
    for i,(f,name,power) in enumerate(zip([.36,.60,.02],['Supplied height','Next height','Last column'],['36%','60%','2%'])):
        y=2-i
        ax.add_patch(Rectangle((0,y-.29),1,.58,color=light,lw=0))
        ax.add_patch(Rectangle((0,y-.29),f,.58,color=sun,lw=0))
        ax.plot([f,f],[y-.3,y+.3],c=rust,lw=1.05)
        t(ax,-.036,y,name,'right',ink,10.3,'bold')
        t(ax,f+.02,y,power+' set aside','left',rust,9.8,'bold')
    for x in (0,1):ax.plot([x,x],[-.3,2.3],c=edge,lw=.85)
    fig.text(.258,.927,'A period, starting at the excluded arc',c=gray,fontsize=10.5,ha='left',weight='bold')
    save(fig,'arcs')

def stagger_picture():
    # Positions are deliberately expanded in both directions.
    fig,ax=plt.subplots(figsize=(7.4,2.95))
    fig.subplots_adjust(left=.13,right=.975,top=.82,bottom=.17)
    ax.set(xlim=(-1.25,1.25),ylim=(-.58,2.65))
    ax.set_xticks([-1,0,1],['−62.5 m','Middle line','+62.5 m'])
    ax.set_yticks([2,1,0],['k − h','k','k + h'])
    ax.tick_params(axis='both',pad=6)
    for spine in ax.spines.values():spine.set_visible(False)
    for x in (-1,0,1):
        ax.plot([x,x],[-.33,2.27],c=gray if x==0 else edge,lw=.9,ls=(0,(2,3.5)))
    for i,(name,b) in enumerate(zip(['1 − 1000 h','1 − 2000 h','1 − 3000 h'],[.90,.80,.70])):
        y=2-i
        ax.plot([-1.18,1.18],[y,y],color=edge,lw=1)
        ax.scatter([-b,b],[y,y],s=70,color=sea,ec='white',lw=1.1,zorder=6)
        ax.plot([0,b],[y,y],c=sea,lw=1.4)
        t(ax,b/2,y+.238,name,'center',sea,10.1,'bold')
    fig.text(.018,.913,'Frequency',c=gray,fontsize=10,ha='left',weight='bold')
    fig.text(.55,.913,'Distance from the middle in half-widths',c=gray,fontsize=10,ha='center',weight='bold')
    save(fig,'stagger')

def five_picture():
    # Board coordinates exaggerated as in stagger_picture.
    fig,ax=plt.subplots(figsize=(7.4,2.38))
    fig.subplots_adjust(left=.12,right=.975,top=.925,bottom=.205)
    ax.set(xlim=(-1.25,1.25),ylim=(-.5,2.46))
    ax.set_xticks([-1,0,1],['−62.5 m','Middle line','+62.5 m'])
    ax.set_yticks([2,1,0],['k − h','k','k + h'])
    ax.tick_params(axis='both',pad=6)
    for spine in ax.spines.values():spine.set_visible(False)
    for x in (-1,0,1):
        ax.plot([x,x],[-.33,2.36],c=gray if x==0 else edge,lw=.9,ls=(0,(2,3.5)))
    for y in [0,1,2]:ax.plot([-1.18,1.18],[y,y],color=edge,lw=1)
    for i,(b,title) in enumerate([(.80,'1 − 2000 h'),(.70,'1 − 3000 h')]):
        y=1-i
        ax.plot([0,b],[y,y],c=sea,lw=1.4)
        ax.scatter([-b,b],[y,y],s=82,color=sea,ec='white',lw=1.1,zorder=6)
        t(ax,b/2,y+.245,title,'center',sea,10.1,'bold')
    ax.scatter([0],[2],s=90,color=rust,ec='white',lw=1.1,zorder=6)
    t(ax,.09,2.235,'One mark at zero','left',rust,10.6,'bold')
    save(fig,'five')

def three_picture():
    fig,ax=plt.subplots(figsize=(7.4,1.80))
    fig.subplots_adjust(left=.018,right=.98,top=.94,bottom=.06)
    ax.set(xlim=(-.022,1),ylim=(0,1))
    ax.set_axis_off()
    for x,label in zip([.128,.621],['Wait for two readings','Commit to all three sites']):
        t(ax,x+.056,.91,label,'center',ink,11,'bold')
    for left in [0,.493]:
        for i in [0,1]:
            ax.scatter([left+.042+.08*i],[.555],s=150,c=sea,ec='white',lw=.6,zorder=6)
        ax.plot([left+.01,left+.154],[.39,.39],lw=.9,c=edge)
        t(ax,left+.08,.204,'First two','center',gray,10.1)
    ax.annotate('',xy=(.28,.695),xytext=(.17,.595),arrowprops=dict(arrowstyle='-|>',color=blue,lw=1,shrinkB=7))
    ax.annotate('',xy=(.28,.39),xytext=(.17,.538),arrowprops=dict(arrowstyle='-|>',color=blue,lw=1,shrinkB=7))
    ax.scatter([.28],[.695],s=130,c=blue,ec='white',lw=.6)
    ax.scatter([.28],[.39],s=115,facecolors='white',edgecolors=blue,lw=1.4)
    t(ax,.306,.695,'Here?','left',blue,10,'bold')
    t(ax,.306,.39,'Or here?','left',blue,10,'bold')
    ax.scatter([.698],[.555],s=150,c=rust,ec='white',lw=.6,zorder=6)
    t(ax,.765,.56,'Two settings can fit','left',rust,10.1,'bold')
    ax.plot([.462,.462],[.13,.94],lw=.9,c=edge)
    save(fig,'third_choice')

def two_cuts():
    # Exact phases at the two cuts removed before evaluating. This
    # avoids subtracting large almost equal arguments in the plot.
    pi=np.pi
    k=(29*pi)**2;d=pi/199;v=261803*pi/k
    h=2*S(v-99)*np.sin(d*v)
    r=np.sqrt(k+d)
    beta=r*(h/np.sin(d/(r+29*pi))-1)
    a=np.linspace(0,d,501)
    s=np.sqrt(k+a)
    x=1e12*a/(k*(k+a))
    p=62500*(1+beta/s)*np.sin(a/(s+29*pi))
    q=125000*S(v-99)*np.sin(a*v)
    fig,ax=plt.subplots(figsize=(7.4,3.18))
    fig.subplots_adjust(left=.067,right=.972,bottom=.225,top=.828)
    ax.set(xlim=(-3,x[-1]+3),ylim=(-.29,5.93))
    ax.set_xticks([0,50,100,150,200,x[-1]],['0','50','100','150','200','229.14'])
    ax.set_yticks([0,1,2,3,4,5])
    ax.grid(axis='y',ls=(0,(3,4)),lw=.57,color='#d8e2e0')
    ax.tick_params(axis='y',pad=6)
    ax.set_xlabel('Distance towards the join from cut A (nanometres)',fontsize=10.2,labelpad=6)
    t(ax,-2,7.03,'Crest displacement to the left (millimetres)',col=ink,size=10.8,weight='bold')
    for xx,mark in [(0,'A'),(x[-1],'B')]:
        ax.plot([xx,xx],[-.25,5.93],color=gray,ls=(0,(2,3)),lw=.86)
        t(ax,xx,6.25,mark,'center',ink,10.6,'bold')
    ax.fill_between(x,p,q,color='#f3ece0',lw=0)
    ax.plot(x,p,color=rust,lw=2)
    ax.plot(x,q,color=sea,lw=2)
    ax.plot([0,x[-1]],[0,p[-1]],'o',color=ink,ms=7.4,zorder=7,mec='white')
    ax.plot([x[250],x[250]],[p[250],q[250]],color=blue,lw=1.55)
    ax.scatter([x[250]]*2,[p[250],q[250]],s=34,c=[rust,sea],ec='white',lw=.85,zorder=6)
    t(ax,9,5.20,'I   A finite dry walk',col=sea,size=10.6,weight='bold')
    ax.plot([53,76],[4.83,q[166]+.15],c=sea,lw=.84)
    t(ax,220,.53,'V   Only infinite dry paths','right',rust,10.6,'bold')
    ax.plot([161,151],[.94,p[330]-.17],c=rust,lw=.84)
    save(fig,'two_cuts')

if __name__ == "__main__":
    curve(); routes(); spokes(); cuts(); switch()
    harmonic(); limits(); prices(); sixstrip()
    overview(); window_proof(); scale_plot(); pin_plot(); marks_plot()
    separation_plot(); common_plot(); overlap_plot()
    add_plot(); quadrant_plot(); error_plot()
    pair_picture(); hidden_slices(); stagger_picture(); five_picture(); three_picture(); two_cuts()
