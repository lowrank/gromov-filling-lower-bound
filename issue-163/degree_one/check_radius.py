"""Verify the analytic gain using the published Lemma 7.1 as input.
Run with python3 -B check_radius.py profile72.json.gz (standard library only).
"""
from fractions import Fraction as Q
from hashlib import sha256
import gzip
import json
import sys

raw = gzip.open(sys.argv[1], 'rb').read()
digest = ('ecd0e6dd1c44c87de3913798cef0f096'
          'da113a396b6b74cde363511f833f644f')
if sha256(raw).hexdigest() != digest:
    raise ValueError("Expected the certificate used in Lemma 7.1")
d = json.loads(raw)
B, L = d['B'], len(d['ts'])
r = [Q(x,B) for x in d['r']]
def slack(entry):
    N, *w = entry
    w.append(0)
    beta = [(L-i)*w[i] - (L-i-1)*w[i+1] for i in range(L)]
    return Q(N,B) - sum(Q(z,(2*i+1)*L*B) for i,z in enumerate(beta))

gain = Q(0)
for k in range(1,len(r)-1):
    s,t = map(slack,d['profile'][2*k:2*k+2])
    gain += (r[k+1]-r[k])**2 * (s+2*t) / (6*r[k])
q_lower = Q(608112739075975796,10**18) + gain
pi_upper = Q(3141592653589793239,10**18)
print("floor of 10^18 times the action gain", int(10**18*gain))
print("lower bound on the new action floor", int(10**18*q_lower))
print("strict area bound in 10^-12 units", int(32*10**12*q_lower/pi_upper))
