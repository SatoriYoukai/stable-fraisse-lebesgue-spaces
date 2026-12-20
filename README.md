# Sharp orbit distances in $L_p[0,1]$ and the stable Fraïssé property

Siyuan Li

The [paper](main.pdf) and its [LaTeX source](main.tex) answer
[Problem 4.13 of Cabello Sánchez, Ferenczi and Randrianantoanina](https://arxiv.org/pdf/2012.08344v2#page=39).
Over either the real or the complex field, the only stable Fraïssé
space among $L_p[0,1]$ for $1\le p<\infty$ is $L_2$.

## Quantitative result

Let $d>1$. Consider linear maps from a common finite-dimensional
subspace of $L_p[0,1]$ to $L_p[0,1]$ whose norm ratios belong to
$[d^{-1},d]$. The orbit distance is the infimum of the operator
norm difference after composing the first map with a surjective
linear isometry of the ambient space.

For $p\ne2$, the supremum over all finite-dimensional subspaces and
all such pairs of maps is $2^{1/p}d$. Fixing the second map to be
the inclusion gives the supremum $(1+d^p)^{1/p}$. The paper also
gives examples with $d-1$ exponentially small in the dimension.

Two samples of sparse sign vectors approximate the same norm on
the entire coefficient space. Each row in one sample shares few
nonzero coordinates with every row in the other. A linear isometry
preserves disjointness when $p\ne2$. This forces a large sum of
column errors for every alignment.

## Verification

The [Lean project](lean/README.md) proves the real $L_1$ counterexample
with $\varepsilon=1/8$ using the full sign cube and one short sample.
See the [final theorem](lean/Stable/Finish.lean) and the [axiom audit](lean/Audit.lean).
The quantitative formulas and the remaining exponents and scalar field
are covered by the mathematical proof.

With GNU Coreutils, pdfLaTeX with the AMS packages, geometry and hyperref,
Elan, Git and network access, run

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Stable
lake env lean Audit.lean
~~~

A rebuilt PDF may have different metadata.

## Disclosure

Siyuan Li set the research goals and acceptance criteria.
OpenAI Codex with GPT models developed all proofs, wrote the manuscript
and the Lean code, and conducted the internal reviews.
There has been no independent human verification.
