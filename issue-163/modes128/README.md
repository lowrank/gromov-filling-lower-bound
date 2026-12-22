# 128 Fourier modes and circle filling area

For the intrinsic circle of length 2π, the infimum of the areas of its orientable isometric fillings is **strictly greater than 6.196405027085**. This is a computer-assisted lower bound in every genus. The certificate in this folder gives 6.196401895196 on its own. The [scalar cap](../scalar_cap/README.md) refinement raises it to 6.196405027085 using the same data. The previous value was 6.195552004622 ([probability](../probability/README.md)). The sharp comparison with 2π remains open.

## What is new

No new manuscript is needed. The proof is the one in [Shared Fourier moments and interpolation of area bounds](../probability/mixture.pdf), with its inputs from [profile_fourier](../profile_fourier/profile_fourier.pdf) and the [radial correction](../degree_one/radius.pdf). Those results are stated for any number of modes L and any partition into intervals.

This folder applies them to a new certificate:

| | probability (previous) | modes128 (this folder) |
| --- | --- | --- |
| Fourier modes L | 76 | 128 |
| Radial intervals | 72 | 228 |
| Angular / profile matrices | 286 / 284 | 910 / 908 |
| Interior mixture tests | 1080 | 3420 |
| Strict area bound | 6.195552004622 | 6.196401895196 |

Most of the new intervals refine the strip near the equator, where most of the remaining loss lay.

## Exact replay

Use Python 3.10 or later and the standard library only. From this directory, run

~~~sh
python3 -B verify_candidate.py modes128.json.gz
~~~

The run takes about 27 minutes with the five worker processes the driver starts.

The driver checks the SHA-256 digest of the decompressed certificate before using it. It reads the scale B = 2⁵⁰ and the mode count L = 128 from the certificate and checks every dimension against them. It then checks:

- every angular and profile matrix, with `../profile_fourier/supplement/check_profile.py`;
- the integrated radial action, with `../degree_one/verify.py`;
- the two mixture increments at every interior node, with `check_mixture_L.py`.

Finally it divides by an upper bound on π from Machin's formula. All arithmetic is exact (integers and fractions). The driver also refuses any result not above 6.196337442801, the value of an intermediate certificate on the same mesh with 76 modes.

Expected output follows.

~~~text
SHA256 b034a72dafd32f9dc1319e48801152c190485f23397fe5133a3bae0d360791ad
Cells 228 L 128 B 1125899906842624
Angular matrices 910 profile matrices 908
Interior mixture tests 3420
Profile floor in units of 10^-18 608226328692621200
Radial floor in units of 10^-18 608227686003880288
Angular increment floor in units of 10^-18 95422793009705
Cap shift increment floor in units of 10^-18 7224723054418
Combined floor in units of 10^-18 608330333519944412
Verified strict area bound 6.196401895196
~~~

## The mixture checker for general L

[check_mixture.py](../probability/check_mixture.py) fixes B and L = 76 as module constants. [check_mixture_L.py](check_mixture_L.py) is a copy that takes B and L as arguments instead. It changes no integer computation.

The two scripts give identical exact fractions on the 76-mode intervals that were tested. The worker processes receive B and L in every job, so they do not depend on module state. This matters because Python 3.14 starts workers with forkserver on Linux, and a worker re-imports its module.

The unused `verify` function at the end of the copy still refers to the published 76-mode data. The driver calls only `interval` and the functions it reaches.

To see the whole difference, run

~~~sh
diff ../probability/check_mixture.py check_mixture_L.py
~~~

## Files and checksums

~~~sh
sha256sum --check SHA256SUMS
~~~
