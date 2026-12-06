import itertools, numpy as np
from scipy.spatial.transform import Rotation
def L(c, tau): return np.maximum(0.0, 2*tau**2*(1+c)*(2 - tau**2*(1-c)))
pts = np.array([[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]], float); w=1/6
subsets = [np.array(b, bool) for b in itertools.product([0,1], repeat=6)]
proper = [s for s in subsets if 0 < s.sum() < 6]
f = lambda m: "".join("1" if b else "0" for b in m)
R = Rotation.random(60000, random_state=3).as_matrix()
C = np.einsum('ki,nmi->nkm', pts, np.einsum('nij,mj->nmi', R, pts))
tau, beta = 1.2, 5.0
Lm = L(C, tau)*w*w
allneg = 0; tot = 0; minloc = 0
for past in [np.array(b,bool) for b in ([1,1,1,0,0,0],[1,1,1,1,1,0],[1,0,0,0,0,0])]:
    plus = Lm[:, :, ~past].sum(-1); minus = Lm[:, :, past].sum(-1)
    best = {}
    for pastt in subsets:
        if pastt.sum() != past.sum(): continue
        E = np.exp(beta*np.where(pastt[None,:], plus, -minus))
        best.setdefault('tot', []).append((np.log(E.prod(-1).mean()), f(pastt)))
        for V in proper:
            best.setdefault(f(V), []).append((np.log(E[:, V].prod(-1).mean()), f(pastt)))
    Stot = min(best['tot'])
    print(f"vacuum past {f(past)}: S_total = {Stot[0]:+.4f} (argmin past~={Stot[1]})")
    for V in ([1,1,0,0,0,0],[1,0,1,0,1,0],[1,0,0,0,0,0],[1,1,1,1,0,0]):
        V = np.array(V,bool); a = min(best[f(V)]); b = min(best[f(~V)])
        print(f"   V={f(V)}: S(V) = {a[0]:+.4f} (past~={a[1]})   S(V^c) = {b[0]:+.4f} (past~={b[1]})   E = {Stot[0]-a[0]-b[0]:+.4f}")
    for V in proper:
        a = min(best[f(V)])[0]; tot += 1; allneg += a < 0; minloc = min(minloc, a)
print(f"localized entropies S(V): {allneg} of {tot} are negative; most negative {minloc:+.4f}")
