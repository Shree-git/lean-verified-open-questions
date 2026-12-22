# brute check of the balancing bound: t smallest of any integer list (len r, sum A) <= t*v+max(0,t-r+u)
import itertools
bad=0;cnt=0
for r in range(1,7):
    for lst in itertools.combinations_with_replacement(range(-4,6),r):
        A=sum(lst); v=A//r; u=A-r*v
        for t in range(0,r+1):
            cnt+=1
            if sum(sorted(lst)[:t])>t*v+max(0,t-r+u): bad+=1
print("balancing bound cases",cnt,"violations",bad)
