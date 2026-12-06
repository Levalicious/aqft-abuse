"""Finster's entanglement entropy WITH his infimum over past sets, on the
octahedron minimiser, averaging over the whole rotation group.

With the full group the functional does not depend on h (Haar invariance), so
  S_total(Omega)  = min over admissible past~ of cgf(beta * gamma)
  S(Omega, V)     = min over admissible past~ of cgf(beta * gamma_V)
  E(Omega, V)     = S_total - S(V) - S(V^c)
where admissible means |past~| = |Omega| (zero Haar mean of the total).
Deviations from the paper: whole group instead of his subset G^{t0}; every
subset allowed as a past set; no time cutoff; kappa = 0."""
import itertools
import numpy as np
from scipy.spatial.transform import Rotation

def L(c, tau): return np.maximum(0.0, 2*tau**2*(1+c)*(2 - tau**2*(1-c)))
pts = np.array([[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]], float)
w = 1/6
subsets = [np.array(b, bool) for b in itertools.product([0,1], repeat=6)]
proper = [s for s in subsets if 0 < s.sum() < 6]
f = lambda m: "".join("1" if b else "0" for b in m)

def cgfs(C, tau, beta, past):
    """returns dict: for each admissible past~, array over V-index of
    (cgf total, cgf V, cgf V^c)"""
    Lm = L(C, tau) * w * w
    plus = Lm[:, :, ~past].sum(-1); minus = Lm[:, :, past].sum(-1)
    out = {}
    for pastt in subsets:
        if pastt.sum() != past.sum(): continue
        E = np.exp(beta * np.where(pastt[None, :], plus, -minus))
        tot = np.log(E.prod(-1).mean())
        out[f(pastt)] = (tot, np.array([[np.log(E[:, V].prod(-1).mean()),
                                         np.log(E[:, ~V].prod(-1).mean())] for V in proper]))
    return out

def experiment(tau, beta, seeds=(11, 12, 13, 14, 15, 16), N=15000):
    # one representative vacuum past set per size (sizes 1..5) plus a few shapes of size 3
    pasts = [np.array(b, bool) for b in
             ([1,0,0,0,0,0],[1,1,0,0,0,0],[1,0,1,0,0,0],[1,0,1,0,1,0],[1,1,1,0,0,0],
              [1,1,1,1,0,0],[1,1,1,0,1,0],[1,1,1,1,1,0])]
    Es = []
    for sd in seeds:
        R = Rotation.random(N, random_state=sd).as_matrix()
        C = np.einsum('ki,nmi->nkm', pts, np.einsum('nij,mj->nmi', R, pts))
        row = []
        for past in pasts:
            d = cgfs(C, tau, beta, past)
            Stot = min(v[0] for v in d.values())
            loc = np.min(np.stack([v[1] for v in d.values()]), axis=0)   # (nV, 2)
            row.append(Stot - loc[:, 0] - loc[:, 1])
        Es.append(np.array(row))
    Es = np.array(Es)                       # (seeds, pasts, nV)
    mean = Es.mean(0); se = Es.std(0) / np.sqrt(len(seeds))
    print(f"tau={tau:.4f} beta={beta}")
    for i, past in enumerate(pasts):
        neg = int((mean[i] < -4*se[i]).sum()); pos = int((mean[i] > 4*se[i]).sum())
        j0, j1 = mean[i].argmin(), mean[i].argmax()
        print(f"  vacuum past {f(past)}: E<0 for {neg}, E>0 for {pos}, unresolved {62-neg-pos} of 62 regions V | "
              f"min {mean[i,j0]:+.5f}+-{se[i,j0]:.5f} (V={f(proper[j0])})  "
              f"max {mean[i,j1]:+.5f}+-{se[i,j1]:.5f} (V={f(proper[j1])})")

for tau in (1.2, np.sqrt(2)):
    experiment(tau, 5.0)
