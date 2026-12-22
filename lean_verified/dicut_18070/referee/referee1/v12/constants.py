# Exact/50-digit check of the Step 5-6 constants of Theorem F (PROOF.md v1.2, Section 8).
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps = 50
e0 = (1 + Fr(3, 6**4))**3
print("e0 =", mp.mpf(e0.numerator)/e0.denominator, e0 < Fr('1.00697'))
q1 = e0/Fr('6.75') + Fr(1, 6); print("q1 =", float(q1), q1 < Fr('0.31585'))
sq = mp.sqrt(mp.mpf(e0.numerator)/e0.denominator)
l1 = 2*mp.mpf(q1.numerator)/q1.denominator/6 + mp.mpf(1)/36 + sq/3
print("l1 =", l1, l1 < mp.mpf('0.46756'))
print("36 q1 l1 (with bounds) =", 36*0.31585*0.46756, 36*mp.mpf('0.31585')*mp.mpf('0.46756') < mp.mpf('5.32'))
y1 = mp.mpf('1.125') + mp.mpf('0.46756')/6; print("y1 =", y1, y1 < mp.mpf('1.20293'))
print("1/Lambda0 check: 12 beta^2 =", 12*Fr(3,4)**2)
Y1 = mp.mpf('1.20293')
def F(u): return (3*(Y1 + 1/(6*u**3))**2 + 3*(1 + 2*Y1/u**4 + 1/u**7))/(mp.mpf(1)/2 - 1/(6*u**7))
print("F(6) =", F(mp.mpf(6)), F(mp.mpf(6)) < mp.mpf('14.71'))
print("bracket parts:", Y1 + mp.mpf(1)/1296, 1 + 2*Y1/1296 + mp.mpf(1)/6**7, mp.mpf(1)/2 - mp.mpf(1)/(6*6**7))
print("[3(1.20371)^2+3(1.00186)]/0.49999 =", (3*mp.mpf('1.20371')**2 + 3*mp.mpf('1.00186'))/mp.mpf('0.49999'))
print("monotone: F decreasing on u>=6 (each u-term decreasing):", all(F(mp.mpf(6)+i/10) >= F(mp.mpf(6)+(i+1)/10) for i in range(500)))
print("(M1): (3/8)*6 =", 2.25, "> l1")
