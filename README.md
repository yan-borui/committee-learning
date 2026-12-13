# Learning a Committee from Partial Rankings

[Paper](paper/Committee.pdf) · [Supplement](paper/Supplement.pdf) · [Lean proofs](lean/README.md) · [Release v1.0.0](https://github.com/yan-borui/committee-learning/releases/tag/v1.0.0)

How many voters should we ask, and how many candidates should each voter rank? This preprint studies randomized selection of a committee from partial rankings. Each voter has unit-sum utilities and values a committee according to her favorite member.

For expected welfare, sample size and ballot length impose separate constraints. When $m/k^2$ grows, matching the distortion rate of a census with full rankings requires order $k\sqrt m$ sampled voters and order $\sqrt m/k$ names per ballot. Here $m$ is the number of candidates and $k$ is the committee size. Together these two amounts suffice.

For a single winner and full rankings, the distinction between the mean and higher moments is especially sharp. Matching the census rate takes order $\sqrt m$ random ballots for the mean. For each fixed raw moment of order $p>1$, one random ballot suffices. Higher moments reward occasional strong outcomes and give no assurance of high welfare in a particular election.

## Materials

| Files | Contents |
| --- | --- |
| [Paper and supplement](paper/) | Preprint, supplementary proofs, LaTeX sources and [build instructions](paper/README.md) |
| [Lean project](lean/) | Lean 4.36.0 sources, pinned dependencies, [proof coverage](lean/README.md) and [verification output](lean/verification.txt) |

The formalization includes the census bounds at the mean, the one-ballot upper bound for real orders and matching bounds for one winner at the second moment with full rankings. The paper gives the general sampling argument and the full characterization for bounded real orders.

The [versioned release](https://github.com/yan-borui/committee-learning/releases/tag/v1.0.0) contains both PDFs, a LaTeX archive and a supplement archive with the Lean project.
