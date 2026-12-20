# Failure of the stable Fraïssé property in real L¹[0,1]

[Finish.lean](Stable/Finish.lean) proves `Stable.counterexample_L1` and
`Stable.not_stable_L1`. They give a negative answer over the reals at
$p=1$ to [Problem 4.13](https://doi.org/10.1007/s40863-021-00234-3).
This suffices to refute the universal assertion. The classification
over both fields, the sharp distances and the exponential estimate
are proved separately in the paper.

## Statement

`Stable.X` uses Mathlib's real $L^1$ with volume on the subtype
$[0,1]$. The subspace has the induced norm. For every positive
$\delta$ the theorem produces a finite-dimensional subspace and two
continuous linear maps with norm ratios in
$[(1+\delta)^{-1},1+\delta]$ on nonzero vectors. For every surjective
real linear isometry of the ambient space the operator norm of the
difference after alignment exceeds $1/8$.

## Proof map

* [Basic](Stable/Basic.lean) fixes the sign, dot product and Euclidean ball.
  [Moment](Stable/Moment.lean) proves the second and fourth moment
  bounds and the first moment lower bound.
* [Symm](Stable/Symm.lean) and [Contract](Stable/Contract.lean) use
  finite averages with a vector selected for each outcome.
  [Sample](Stable/Sample.lean) obtains a uniform multiplicative estimate.
* [Geometry](Stable/Geometry.lean) assigns weight $1/2$ to cube rows
  with low correlation with every sample row and zero otherwise.
  Their average weight is at least $1/4$.
* [Atoms](Stable/Atoms.lean) realizes normalized finite sums in the
  Lebesgue space. [Orbit](Stable/Orbit.lean) uses preservation of
  disjointness to turn the row estimates into a column estimate.
* [Finish](Stable/Finish.lean) descends the sample map to the range
  of the full cube map, takes the inclusion as the second map, and
  tests the operator norm on a unit column.

## Rebuild

The [toolchain](lean-toolchain) pins Lean 4.33.1.
The [Lake configuration](lakefile.toml) and [manifest](lake-manifest.json)
pin Mathlib and its dependencies. With Elan, Git, GNU Coreutils and
network access, run in this directory

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Stable
lake env lean Audit.lean
~~~

[Audit.lean](Audit.lean) prints the definitions, the two theorem types
and their axiom dependencies. The expected dependencies are
`propext`, `Classical.choice` and `Quot.sound`.
No external certificates are needed.
