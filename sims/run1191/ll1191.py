# Landau and Lifshitz's identity on a general metric at a point, from the metric's value and its
# first and second slopes taken at random. No functions, no series: only algebra at one point.
import numpy as np
rng=np.random.default_rng(1191); E=np.einsum
def trial(scale):
    eta=np.diag([-1.0,1,1,1])
    a=rng.normal(size=(4,4)); g=eta+scale*(a+a.T)/2
    b=rng.normal(size=(4,4,4)); dg=scale*(b+b.transpose(0,2,1))/2                 # dg[e,a,b] = d_e g_ab
    c=rng.normal(size=(4,4,4,4)); c=(c+c.transpose(1,0,2,3))/2; ddg=scale*(c+c.transpose(0,1,3,2))/2  # ddg[e,f,a,b]
    gi=np.linalg.inv(g)
    dgi=-E('ab,ebc,cd->ead',gi,dg,gi)
    ddgi=-E('ab,efbc,cd->efad',gi,ddg,gi)+E('ab,ebc,cd,fdh,hk->efak',gi,dg,gi,dg,gi)+E('ab,fbc,cd,edh,hk->efak',gi,dg,gi,dg,gi)
    # Einstein's tensor from the definition
    Gam=0.5*(E('ad,bdc->abc',gi,dg)+E('ad,cdb->abc',gi,dg)-E('ad,dbc->abc',gi,dg))
    S=lambda X: X  # helper
    T1=dg.transpose(1,0,2)                                                            # [d,b,c] -> d_b g_dc as [d,b,c]
    brack=E('bdc->dbc',dg)+E('cdb->dbc',dg)-E('dbc->dbc',dg)                          # [d,b,c]
    dbrack=E('ebdc->edbc',ddg)+E('ecdb->edbc',ddg)-E('edbc->edbc',ddg)                # [e,d,b,c]
    dGam=0.5*(E('ead,dbc->eabc',dgi,brack)+E('ad,edbc->eabc',gi,dbrack))             # d_e Gam^a_bc
    Ric=E('aabc->bc',dGam)-E('caba->bc',dGam)+E('aad,dbc->bc',Gam,Gam)-E('acd,dba->bc',Gam,Gam)
    R=E('bc,bc->',gi,Ric); Gup=E('ac,bd,cd->ab',gi,gi,Ric)-0.5*gi*R
    # the textbook's variable and its slopes
    det=np.linalg.det(g)
    if det>=0: return None
    r=np.sqrt(-det)
    L1=E('ab,eba->e',gi,dg); L2=E('ab,efba->ef',gi,ddg)-E('ab,ebc,cd,fda->ef',gi,dg,gi,dg)
    dr=0.5*r*L1; ddr=0.5*r*L2+0.25*r*np.outer(L1,L1)
    G0=r*gi; dG=E('e,ab->eab',dr,gi)+r*dgi
    ddG=E('ef,ab->efab',ddr,gi)+E('e,fab->efab',dr,dgi)+E('f,eab->efab',dr,dgi)+r*ddgi
    # second slopes of (G^ab G^lm - G^al G^bm) over l, m
    def dd_prod(i1,i2,o):   # d_l d_m (G^{i1} G^{i2}) with index strings
        return (E(f'lm{i1},{i2}->{o}',ddG,G0)+E(f'l{i1},m{i2}->{o}',dG,dG)+E(f'm{i1},l{i2}->{o}',dG,dG)+E(f'{i1},lm{i2}->{o}',G0,ddG))
    lhs=dd_prod('ab','lm','ab')-dd_prod('al','bm','ab')
    # the textbook's stress of the field, times 16 pi (-g)
    t=(E('lab,mlm->ab',dG,dG)-E('lal,mbm->ab',dG,dG)
       +0.5*E('ab,lm,pln,npm->ab',gi,g,dG,dG)
       -(E('al,mn,pbn,lmp->ab',gi,g,dG,dG)+E('bl,mn,pan,lmp->ab',gi,g,dG,dG))
       +E('lm,np,nal,pbm->ab',g,gi,dG,dG)
       )
    K=2*E('al,bm->ablm',gi,gi)-E('ab,lm->ablm',gi,gi)
    Q=2*E('np,qr->npqr',g,g)-E('pq,nr->npqr',g,g)
    t=t+0.125*E('ablm,npqr,lnr,mpq->ab',K,Q,dG,dG)
    res=2*(-det)*Gup+t-lhs
    return np.abs(res).max(), np.abs(lhs).max(), np.abs(2*(-det)*Gup).max(), np.abs(t).max()
for scale in (0.05,0.2,0.5):
    out=[o for o in (trial(scale) for _ in range(8)) if o is not None]
    print("size of the metric's departure %.2f : largest left over %.2e ; sizes: second slopes %.2e, Einstein %.2e, field's stress %.2e"%(scale,max(o[0] for o in out),max(o[1] for o in out),max(o[2] for o in out),max(o[3] for o in out)))
