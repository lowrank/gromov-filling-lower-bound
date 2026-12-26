"""Optional discovery step. No floating point operations enter the verification."""
import gzip
import json
import sys

import numpy as np
from scipy.linalg import solve

from check_pole import blocks


def pencil(d, i):
    C, S, top, left, diag, step = blocks(d, i)
    B = d["B"]
    P = d["pole"][i]
    p = len(C)
    T = np.diag(np.array(diag, dtype=float))
    T[0, :] = top
    T[1:, 0] = left[1:]
    T /= (p-1)*step*B
    def metric(G):
        return np.linalg.inv(np.array(G, dtype=float)/(B-P))
    X = metric(C)
    if P == 0:
        X[-1, -1] = 0
    return np.block([[X, -T], [-T.T, metric(S)]])


def shift(d, k):
    M, N = [pencil(d, 2*k+i) for i in (0, 1)]
    H = (M+N)/2
    p = len(M)//2
    main = [0, p]
    rest = [i for i in range(2*p) if i not in main]
    if 0 in d["pole"][2*k:2*k+2]:
        rest.remove(p-1)
    Y = -solve(H[np.ix_(rest, rest)], H[np.ix_(rest, main)], assume_a="pos")
    Z = np.zeros((2*p, 2))
    Z[rest] = (N-M)[np.ix_(rest, rest)]@Y + (N-M)[np.ix_(rest, main)]
    return np.rint(d["B"]*Z).astype(np.int64).tolist()


if __name__ == "__main__":
    with gzip.open(sys.argv[1]) as src:
        data = json.load(src)
    records = [shift(data, k) for k in range(len(data["r"])-1)]
    with open(sys.argv[2], "xb") as out:
        raw = json.dumps(records, separators=(",", ":")).encode()
        out.write(gzip.compress(raw, mtime=0))
