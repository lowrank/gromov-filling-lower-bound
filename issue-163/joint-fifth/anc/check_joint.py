"""Symmetric elimination on a lower triangle, rounding in matrix order."""

def upper_schur(A, n):
    """An upper bound for the NEGATIVE Schur complement of the leading n rows."""
    from check_pole import check
    size = len(A)
    for k in range(n):
        d = A[k][k]
        check(d > 0)
        for i in range(k+1, size):
            y = A[i]
            x = y[k]
            for j in range(k+1, i+1):
                y[j] -= x*A[j][k]//d
            y[i] -= size
    return [[-A[max(i, j)][min(i, j)] for j in range(n, size)] for i in range(n, size)]
