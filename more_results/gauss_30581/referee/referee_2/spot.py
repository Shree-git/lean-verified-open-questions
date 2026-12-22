from mpmath import mp, mpf, exp, pi, mpc, fabs
mp.dps=50
def S(W,u,b,A,L,theta=1):
    return sum(exp(2j*pi*mpf(u*k*k+b*k)/W) for k in range(A,A+L))
for args in [(18,2,1,-9,14),(18,2,1,-9,32),(18,2,1,-9,13),(18,2,1,-9,36)]:
    print(args, mp.nstr(abs(S(*args)),5))
