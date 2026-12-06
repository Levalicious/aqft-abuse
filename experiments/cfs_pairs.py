"""Finster's entropy between two DIFFERENT minimisers of the causal action.

Sphere model (f = 2, n = 1, kappa = 0), tau = 1.2.  By Finster-Schiefeneder
Corollary 4.12 (arXiv:1012.1589) a measure is a generically timelike minimiser
if (a) D >= 0 for every pair in its support and (b) its first moment vanishes
and its second moment is 1/3 (so the l = 1, 2 harmonics integrate to zero).
The octahedron, tetrahedron and cube with equal weights all qualify at
tau = 1.2; this is verified below, together with action = nu_0.

Vacuum rho and interacting rho~ are two different such measures.  Averaging is
over the whole rotation group (so h and the relative orientation drop out);
past sets are half-space cuts; admissible means equal volume, which is exactly
zero Haar mean of the total.  Discrete measures: the same caveat as before.
"""
import itertools
import numpy as np
from scipy.spatial.transform import Rotation

tau = 1.2
def Dfun(c): return 2*tau**2*(1+c)*(2 - tau**2*(1-c))
def L(c): return np.maximum(0.0, Dfun(c))
nu0 = 4*tau**2 - 4*tau**4/3

octa = np.array([[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]], float)
tetra = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]], float)/np.sqrt(3)
cube = np.array(list(itertools.product([1,-1], repeat=3)), float)/np.sqrt(3)
shapes = {"octahedron": octa, "tetrahedron": tetra, "cube": cube}
f = lambda m: "".join("1" if b else "0" for b in m)

print(f"tau = {tau}, lightcone angle {np.degrees(np.arccos(1-2/tau**2)):.1f} deg, nu_0 = {nu0:.6f}")
for name, P in shapes.items():
    n = len(P); G = P @ P.T
    ok_a = (Dfun(G) >= -1e-12).all()
    m1 = np.abs(P.mean(0)).max(); Q = np.abs(P.T @ P/n - np.eye(3)/3).max()
    act = L(G).sum()/n**2
    print(f"  {name:<11}: D >= 0 on support {ok_a}; |first moment| {m1:.1e}; |Q - 1/3| {Q:.1e}; action {act:.6f}")

def cuts_of(P):
    rng = np.random.default_rng(5); out = set()
    for _ in range(20000):
        p = P @ rng.normal(size=3); o = np.argsort(-p)
        for k in range(1, len(P)):
            if p[o[k-1]] - p[o[k]] > 1e-9:
                m = np.zeros(len(P), bool); m[o[:k]] = True; out.add(f(m))
    return [np.array([c == "1" for c in s]) for s in sorted(out)]

def run(vac_name, int_name, beta, seeds=range(6), N=20000):
    Pv, Pi = shapes[vac_name], shapes[int_name]
    nv, ni = len(Pv), len(Pi); w = 1/(nv*ni)
    cv, ci = cuts_of(Pv), cuts_of(Pi)
    propV = [np.array(b, bool) for b in itertools.product([0,1], repeat=ni) if 0 < sum(b) < ni]
    idx = {f(V): i for i, V in enumerate(propV)}
    # admissible: equal volume
    pasts = [p for p in cv if any(abs(p.sum()/nv - q.sum()/ni) < 1e-12 for q in ci)]
    # one representative vacuum past set per size
    reps = {}
    for p in pasts: reps.setdefault(int(p.sum()), p)
    for k, past in sorted(reps.items()):
        adm = [q for q in ci if abs(q.sum()/ni - k/nv) < 1e-12]
        St, SVs, Es, means = [], [], [], []
        for sd in seeds:
            R = Rotation.random(N, random_state=300 + sd).as_matrix()
            C = np.einsum('ki,nmi->nkm', Pi, np.einsum('nij,mj->nmi', R, Pv))     # <x_k, R y_m>
            Lm = L(C) * w
            plus = Lm[:, :, ~past].sum(-1); minus = Lm[:, :, past].sum(-1)
            per = [np.where(q[None, :], plus, -minus) for q in adm]
            means.append(max(abs(p_.sum(-1).mean()) for p_ in per))
            Ex = [np.exp(beta*p_) for p_ in per]
            Stot = min(np.log(E.prod(-1).mean()) for E in Ex)
            SV = np.array([min(np.log(E[:, V].prod(-1).mean()) for E in Ex) for V in propV])
            SVc = np.array([SV[idx[f(~V)]] for V in propV])
            St.append(Stot); SVs.append(SV); Es.append(Stot - SV - SVc)
        St = np.array(St); SVs = np.array(SVs); Es = np.array(Es); ns = len(St)
        sm, sse = SVs.mean(0), SVs.std(0)/np.sqrt(ns); em, ese = Es.mean(0), Es.std(0)/np.sqrt(ns)
        print(f"  vacuum {vac_name} past {f(past)} | interacting {int_name}, {len(adm)} admissible cuts, beta {beta}:")
        print(f"      S_total = {St.mean():+.5f} +- {St.std()/np.sqrt(ns):.5f}   (max |Haar mean of total| {max(means):.1e})")
        print(f"      localised S(V) over {len(propV)} regions: {(sm < -4*sse).sum()} negative, {(sm > 4*sse).sum()} positive, "
              f"range [{sm.min():+.4f}, {sm.max():+.4f}]")
        print(f"      E(V): {(em < -4*ese).sum()} negative, {(em > 4*ese).sum()} positive, range [{em.min():+.4f}, {em.max():+.4f}]")

print()
for vac, inter in [("octahedron", "tetrahedron"), ("octahedron", "cube"), ("tetrahedron", "octahedron"),
                   ("cube", "octahedron"), ("cube", "tetrahedron"), ("tetrahedron", "cube")]:
    run(vac, inter, 5.0)
