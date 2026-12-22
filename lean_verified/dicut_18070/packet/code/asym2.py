# AI checks only. theta(k)=(E(k)-3kappa^2+kappa)/kappa with the exact E (all s with s^2<=k+1).
import sys
from conds5 import Efun
lo,hi=int(sys.argv[1]),int(sys.argv[2])
mn=(9,0); mx=(-9,0)
for k in range(lo,hi):
    kap=(k/4)**(1/3); th=(Efun(k)-3*kap*kap+kap)/kap
    mn=min(mn,(th,k)); mx=max(mx,(th,k))
print(lo,hi,"min",mn,"max",mx)
