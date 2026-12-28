"""Exact checks for Lemma 18.1 and the example of the two cubes."""
from fractions import Fraction as F
from itertools import product, combinations

if not __debug__:
    raise SystemExit("Assertions must be enabled")

# Crossing coefficient on a grid interval. Use 5 interpolation points
# since both expressions are polynomials of degree at most 4.
for i in range(5):
    x = F(i, 4)
    a, b = x**2 / 2, (1 - x)**2 / 2
    assert 2*(a*(1-a) + b*(1-b)) == F(1, 2) - x**2*(1-x)**2
assert F(3, 2)**2 * 3 < F(13, 5)**2

a, b = F(1, 16), F(1, 8)
boxes = []
for height in (b, -b):
    vertices = [tuple(v)+(height, F(0)) for v in product((-a, a), repeat=3)]
    boxes.append(vertices)
    for p in vertices:
        assert max(abs(u-v) for u, v in zip(p, p[1:] + (-p[0],))) <= F(3, 16) < F(1, 5)

assert 12*(2*a)**2/2 == F(3, 32)
for axes in combinations(range(5), 3):
    def project(cube):
        return {tuple(p[i] for i in axes) for p in cube}
    images = list(map(project, boxes))
    if axes == (0, 1, 2):
        assert images[0] == images[1]
    else:
        assert all(len(image) < 8 for image in images)

def mixed(cube):
    return [(x, y, (z+t)/2) for x, y, z, t, _ in cube]

images = list(map(mixed, boxes))
assert max(q[2] for q in images[1]) < min(q[2] for q in images[0])
def volume(vertices):
    result = F(1)
    for values in zip(*vertices):
        result *= max(values)-min(values)
    return result
assert [volume(image) for image in images] == [F(1, 1024)]*2
dist = sum(map(volume, images))/2
assert dist == F(1, 1024)
assert F(26, 5*5325) < dist <= F(26, 5*5324)
print("Mixed projection winding distance 1/1024 and hat bound verified")
