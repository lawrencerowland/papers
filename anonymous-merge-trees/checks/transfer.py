"""Finite-dimensional test of smooth transfer, section 24.

An integrable singular density below the continuation interval is paired
against 1 and exp(a z), a in {1,2,...,128} using powers of two. Compute
the Riesz representatives with exact Gram integral formulas at 90 digits,
then independently reintegrate translated densities by Gaussian quadrature.
All exponentials are scaled by exp(-0.84*a) for conditioning. No truncation
is used to justify any infinite-list statement.
"""
from mpmath import mp
mp.dps=90
exps=[0]+[2**i for i in range(8)]
a,b=mp.mpf('.60'),mp.mpf('.84')
h=mp.mpf('.015')
s=mp.mpf('.5')
def integral(p):
    return -mp.expm1(-(b-a)*p)/p if p else b-a
def target(p):
    # Pushforward of (-log v) dv on (0,1), z=s+h*v.
    return mp.exp(p*(s-b))*mp.fsum((p*h)**k/(mp.factorial(k)*(k+1)**2)
                                    for k in range(120))
def main():
    G=mp.matrix([[integral(i+j) for j in exps] for i in exps])
    rhs=mp.matrix([target(p) for p in exps])
    expected=mp.matrix([mp.quad(lambda v:-mp.log(v)*mp.exp(p*(s+h*v-b)),[0,1])
                        for p in exps])
    assert max(abs(u/v-1) for u,v in zip(rhs,expected))<mp.mpf('1.e-68')
    yn,yw=mp.gauss_quadrature(79,'legendre')
    un,uw=mp.gauss_quadrature(22,'legendre')
    phi=[uw[j]*mp.exp(-1/(1-u*u)) for j,u in enumerate(un)]
    phi=[val/mp.fsum(phi) for val in phi]
    nodes=[(b-a)*(t+1)/2+a for t in yn]
    E=mp.matrix([[mp.exp(p*(y-b)) for p in exps] for y in nodes])
    measured=mp.matrix(len(exps),1)
    worst=0
    for u,w in zip(un,phi):
        u=u/100
        # y lies in (.60,.84). Its translate y+u stays inside (.59,.85).
        moments=mp.matrix([target(p)*mp.exp(-p*u) for p in exps])
        coeff=mp.lu_solve(G,moments)
        represented=E*coeff
        for j,p in enumerate(exps):
            observed=(b-a)/2*mp.fsum(weight*val*mp.exp(p*(y+u-b)) for
                                     weight,val,y in zip(yw,represented,nodes))
            worst=max(worst,abs(observed/expected[j]-1))
            measured[j]+=w*observed
    averaged=max(abs(x/y-1) for x,y in zip(measured,expected))
    print("9 coordinates, including the constant and eight dyadic exponents.")
    print("Precision",mp.dps,"digits. Tested 22 translations and 79 spatial nodes.")
    print("Largest relative error by translation:",mp.nstr(worst,6))
    print("Largest relative error after weighted averaging:",mp.nstr(averaged,6))
    print("Finite analogue only. The limiting assertion uses the continuation bound.")
    assert worst<mp.mpf('1.e-38') and averaged<mp.mpf('1.e-38')
if __name__=='__main__':main()
