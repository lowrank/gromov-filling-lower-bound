# Where the gap to 2π remains

The [coupled pole proof](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8082201103) gives an unrestricted orientable lower bound strictly above **6.224080170559**. The present papers do not change that number. They concern limits of the Fourier argument, equality under attainment hypotheses, and constraints on arbitrary fillings and minimizing sequences. The proofs are mathematical manuscripts with integer checks for the stated numerical comparisons. They have not been formalized in Lean.

[Complete archive](../gap.zip) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

## Reading guide

| Paper | Statements and assumptions |
|---|---|
| [Where the radial Fourier bound loses area](gap.pdf) · [TeX](gap.tex) | Every action in the radial family of Theorem 2.1 is below **6.268771043051**, even with the exact planar constraint and pole limits. With a bounded number of position variables the larger class of Section 3 also has a positive uniform deficit. Sections 4 and 5 bound the gain from selected changes and locate the losses of the current certificate by latitude. These are limits on proof methods. |
| [Uniform occupation, one-sided geodesics and the filling area of the circle](rigidity.pdf) · [TeX](rigidity.tex) | A smooth isometric filling attaining the infimum in its fixed orientable topology must be the round hemisphere. Sections 10–12 give the area conclusion under the stated hypotheses on a singular metric. These include exact attainment by an isometric filling smooth up to the boundary and away from finitely many interior flat cone points. Neither existence of a minimizer nor regularity of a general minimizing sequence is assumed as a theorem. |
| [Uniform collar estimates and endpoint laws](collar.pdf) · [TeX](collar.tex) | For every smooth isometric filling the region at distance at least t from the boundary has area at least ((π−3t)/(π+t))² times the infimum in its topology, for 0 < t < π/3. For sequences approaching their infima, the limiting laws of endpoint distance δ in the tensor problem have mean reciprocal at most 2√2/π. This rules out an atom at zero. Antipodal concentration is open. |
| [An isoperimetric constraint on Fourier positions across levels](loop.pdf) · [TeX](loop.tex) | The signed areas below a level constrain the length of its image through a weighted sum of paired singular values. The estimate is sharp at every round level. A normalized multiple cover passes the first-order Stokes tests in the profiles and violates this condition. This example has a multiply traversed boundary and does not furnish an isometric filling. |

## Reproduce the numerical comparisons

Run the following in this directory with Python 3.10 or later. The proof calculations use only the standard library. The data are local. The scripts read compressed inputs directly.

~~~sh
sha256sum --check SHA256SUMS
python3 -B check_adversary.py fine.json.gz
python3 -B position_check.py fine.json.gz
python3 -B check_ceiling.py pole160.json.gz directions.bin.gz
python3 -B check_bands.py pole160.json.gz controls.json.gz
~~~

* The first script bounds all radial actions with one comparison on a grid of 66 by 46 rectangles. Its last two integers in units of 10⁻¹² are 6268771043051 for the strict upper bound and 14414264129 for the strict shortfall from 2π. Both inequalities use the unrounded rational comparison.
* At knot 12 of this comparison the first Fourier position exceeds 0.99999999 and the third is less than 0.102. The second script checks the two intervals. Section 2 proves that no genuine profile can have this pair.
* The third script uses 144 monotone angular tests. It returns 6224512066 and 6238352403 in units of 10⁻⁹, fixing the mixed coefficients in both cases and freeing the constant diagonal entries in the second.
* The last script uses the stored cubic controls. It reports the total deficit in units of 10⁻¹² and the losses by height band in units of 10⁻¹⁰. The last two columns enclose each share in parts per million.

For the full matrix calculation use the following command. It is slower, uses five processes and verifies equality of the rebuilt controls to the stored array before computing the bands.

~~~sh
python3 -B check_bands.py pole160.json.gz controls.json.gz --rebuild
~~~

The files check_joint.py, check_pole.py, pole160.json.gz and shifts.json.gz are byte-for-byte copies of the [earlier supplement](https://github.com/lowrank/gromov-filling-lower-bound/tree/e8654b07f87e28ea1d0fe5c8c61c11d075a94e90/issue-163/coupled_pole/supplement). To verify only the previous area bound using those files run the following.

~~~sh
python3 -B check_joint.py pole160.json.gz shifts.json.gz 5
~~~

An optional floating-point illustration of the multiple-cover example uses NumPy. The proof in the level paper is analytic and independent of this calculation.

~~~sh
python3 -B check_loop.py
~~~

To rebuild the papers, use a TeX installation with the New TX fonts and run the following in a working copy. Check the original hashes before recompiling since PDF metadata may change.

~~~sh
latexmk -pdf -halt-on-error gap.tex rigidity.tex collar.tex loop.tex
~~~
