"""Diagnostic for the supplied certificate at its twelfth positive grid knot."""
from check_adversary import N, PI_LO, PI_HI, check, gzip, json, sys, weights

with gzip.open(sys.argv[1]) as stream:
    data=json.load(stream)
d=data['D'][24]
edges=data['U']
table=[weights(a,b) for a,b in zip(edges,edges[1:])]
for mode in (0,1):
    t = e = 0
    for k, pair in enumerate(table):
        for l, w in enumerate(pair[mode][0]):
            t += d[2*k+l]*w
            e += 2*abs(d[2*k+l])
    check(t>e)
    lo=PI_LO**2*(t-e)/(8*N**2)
    hi=PI_HI**2*(t+e)/(8*N**2)
    print('Frequency', 2*mode+1, 'bounds at scale 10^12',lo*10**12//1,hi*10**12//1+1)
    if mode==0:
        check(10**8*lo>10**8-1)
    else:
        check(10**3*hi<102)
