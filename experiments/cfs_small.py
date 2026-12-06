"""Smallest causal fermion system: f=2, spin dimension n=1.
Points of F: x = (1 + tau v.sigma)/2, v on S^2, tau >= 1.
Lagrangian computed two ways (closed form vs. eigenvalues of xy) as a check.
Then: sign of excess = cgf(X+Y) - cgf(X) - cgf(Y) under Haar on SO(3)."""
import numpy as np
from scipy.spatial.transform import Rotation

sig = [np.array([[0,1],[1,0]],complex), np.array([[0,-1j],[1j,0]]), np.array([[1,0],[0,-1]],complex)]
def op(v, tau): return 0.5*(np.eye(2) + tau*sum(v[i]*sig[i] for i in range(3)))

def L_eig(x, y, kappa):
    lam = np.abs(np.linalg.eigvals(x @ y))
    return 0.5*(lam[0]-lam[1])**2 + kappa*(lam[0]+lam[1])**2   # (1/4n) sum_{i,j} with n=1

def L_closed(c, tau, kappa):
    t = 0.5*(1 + tau**2*c); d = ((tau**2-1)/4)**2
    disc = t**2 - 4*d
    return np.where(disc >= 0, 0.5*disc + kappa*t**2, 4*kappa*d)

rng = np.random.default_rng(0)
def rand_unit(k):
    v = rng.normal(size=(k,3)); return v/np.linalg.norm(v,axis=1,keepdims=True)

# --- check closed form against eigenvalues
tau, kappa = 1.5, 0.1
err = 0
for _ in range(2000):
    v, w = rand_unit(2)
    err = max(err, abs(L_eig(op(v,tau), op(w,tau), kappa) - L_closed(v@w, tau, kappa)))
print("closed form vs eigenvalues, max abs err:", err)

def gammas(xs, ys, past_x, past_y, inV, R, tau, kappa):
    """xs: interacting points (k,3), ys: vacuum points (m,3), unit weights.
    past_x/past_y: boolean masks for Omega-tilde / Omega. inV: mask for V.
    R: (N,3,3). Returns X=gamma_V, Y=gamma_{V^c} arrays of length N."""
    Ry = np.einsum('nij,mj->nmi', R, ys)            # (N,m,3)
    c = np.einsum('ki,nmi->nkm', xs, Ry)            # (N,k,m)
    Lm = L_closed(c, tau, kappa)
    plus = Lm[:, :, ~past_y].sum(-1)                # x in past, y in future
    minus = Lm[:, :, past_y].sum(-1)                # x in future, y in past
    per_x = np.where(past_x[None,:], plus, -minus)  # (N,k)
    return per_x[:, inV].sum(-1), per_x[:, ~inV].sum(-1)

def excess(X, Y, beta, nb=20):
    def ex(X, Y):
        return (np.log(np.mean(np.exp(beta*(X+Y)))) - np.log(np.mean(np.exp(beta*X)))
                - np.log(np.mean(np.exp(beta*Y))))
    parts = [ex(a,b) for a,b in zip(np.array_split(X,nb), np.array_split(Y,nb))]
    return ex(X,Y), np.std(parts)/np.sqrt(nb)

N = 200000
R = Rotation.random(N, random_state=1).as_matrix()
beta = 1.0

print("\n--- designed cases (tau=%.2f kappa=%.2f beta=%.1f) ---" % (tau,kappa,beta))
e = np.array([0,0,1.0]); e2 = np.array([np.sin(0.2),0,np.cos(0.2)])
ys = np.array([e, e2]); 
# A: opposite sides of the time cut, nearby points: X>=0, Y<=0
xs = np.array([e, e2])
for name, past_x, past_y in [
    ("A: x1 past, x2 future (regions straddle the cut)", np.array([True,False]), np.array([True,False])),
    ("B: x1, x2 both past (regions on the same side)",   np.array([True,True]),  np.array([True,False])),
]:
    X, Y = gammas(xs, ys, past_x, past_y, np.array([True,False]), R, tau, kappa)
    ex, se = excess(X, Y, beta)
    print(f"{name}: excess = {ex:+.5f} +- {se:.5f}   corr(X,Y) = {np.corrcoef(X,Y)[0,1]:+.3f}   mean(X+Y) = {np.mean(X+Y):+.4f}")

print("\n--- random configurations ---")
res = []
for trial in range(400):
    k, m = rng.integers(2,6), rng.integers(2,6)
    xs, ys = rand_unit(k), rand_unit(m)
    past_x = rng.random(k) < 0.5; past_y = rng.random(m) < 0.5
    inV = rng.random(k) < 0.5
    if inV.all() or (~inV).all() or past_y.all() or (~past_y).all(): continue
    X, Y = gammas(xs, ys, past_x, past_y, inV, R[:40000], tau, kappa)
    ex, se = excess(X, Y, beta)
    res.append((ex, se))
res = np.array(res)
sig_neg = np.sum(res[:,0] < -4*res[:,1]); sig_pos = np.sum(res[:,0] > 4*res[:,1])
print(f"{len(res)} configs: {sig_neg} negative (>4 sigma), {sig_pos} positive (>4 sigma), "
      f"{len(res)-sig_neg-sig_pos} unresolved; min {res[:,0].min():+.4f}, max {res[:,0].max():+.4f}")
