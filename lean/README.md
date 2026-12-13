# Learning a Committee from Partial Rankings

## Formal results

The project uses Lean 4.36.0 and the Mathlib revision pinned in `lake-manifest.json`. Names in the table belong to the `Voting` namespace. Welfare always includes the entire electorate. Bounds are cross-multiplied against a benchmark committee.

| Paper statement | Declaration | What the proof establishes |
| --- | --- | --- |
| Theorem 1 at the mean | `first` | For $1\le k,t\le m$, distortion lies between $F/8$ and $16F$, where $F=\max\{\min\{m/k,\sqrt m\},m/(kt)\}$. |
| Logarithm at the second moment | `logLower`, `logLowerInterval`, `logLowerAll` | For $k=1$, $p=2$, $m\ge 2^{54}$ and $1\le t\le m$, the census lower bound is $(m\lfloor\log_2 m\rfloor)^{2/3}/2975$. The first two results cover a sequence and intervals with lower bound $dM/17$. |
| Transfer to sampling | `lower_sample`, `sampledLogLower` | A census can average any sample rule over the subsets of the required size. Every census lower bound therefore holds at every budget. This includes the logarithmic lower bound with one sampled voter. |
| Section 4.1, equation (5) | `assigned_sum`, `assigned_moment` | For any voter subset $I$ and assignment $c_i$, $\sum_c z_c=\sum_{i\in I}u_i(c_i)$. For any lottery with inclusion probabilities $q_c$ and real $p\ge1$, $\sum_c q_c z_c^p\le\mathbb E W(S)^p$. |
| Section 4.2, one ballot | `oneBallotMoment`, `oneBallotUpper` | For $k=s=1$, $t=m$ and real $p\ge1$, the equal mixture of a uniform candidate and a harmonic rank on one sampled ballot has distortion at most $2(mH_m)^{p/(p+1)}$. The proof averages over the sampled voter and both branches. |
| Full rankings at every positive budget | `oneFromSample`, `harmonicSampleUpper`, `fullRankSecond` | A one-report rule can be applied at every $s\ge1$ with the same moment. For $k=1$, $t=m\ge2^{54}$ and $Z=(m\lfloor\log_2 m\rfloor)^{2/3}$, the second-moment distortion lies between $Z/2975$ and $4Z$ for every such budget. |
| Lemmas 4 and 5, simulation | `sampleReplay` | For $r\le s$ there is a distribution on streams of $r$ voter identities in each sampled subset. Averaging over a uniform subset of size $\min\{s,n\}$ gives the uniform product law, including repeated identities. |
| Lemma 5, loss identity | `freshLoss` | For fixed predictor coins, a prediction depending only on draws before round $j$ has the same average loss on the next draw as on the population. The prediction can carry an indicator of an event in the history. |
| Section 6.2 and Supplement B | `conditionalMoment` | Given $r\le n$ independent draws from a common finite law with values in $[0,1]$, mean $\mu$ and sum $X$, $\mathbb E X^p\le[p(1+n\mu)]^p e^{e-1}$ for real $p\ge1$. The application first fixes the active band, pools, sample data and output. |

The census proofs use approximate finite minimax and a product construction with their own constants. The simulation proof uses a uniform superset of the distinct draws, as explained in Supplement B. The proof of the conditional moment estimate assumes the product law. Its derivation from the election model, the posterior likelihood bounds, the online weight analysis, the fixed-electorate strengthening and the full real-order and sample theorems remain mathematical proofs in the paper. `AllMoments` and `SampleMoments` in `Voting/Defs.lean` are fixed-order definitions only.

## Reproduction

Use the toolchain in `lean-toolchain` and the locked dependencies. In the directory containing `lakefile.toml`, run the following commands. The initial setup needs network access for uncached dependencies and disk space for Mathlib.

```
lake exe cache get
lake build Voting
lake env lean Voting.lean
```

The reference check compiled all local modules and the root file directly with Lean using the locally cached dependencies. `verification.txt` records the root file's output. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for the listed results. A clean network installation was not part of this check.

## Code map

- `Defs` specifies the electoral model, compatible ballots, lotteries and distortion bounds.
- `Game`, `Response`, `Dominance` and `Ordinal` derive the ordinal guarantee. `Base`, `Hit`, `Head`, `Light`, `Tail` and `First` supply estimates and the census mean theorem.
- `Arrange`, `Blocks`, `Product`, `PoolIncidence`, `PoolUtility` and `PoolLottery` implement ranked pools. `LogLower` and `PoolRate` prove the logarithmic lower bound.
- `OneSample` constructs a sample rule and transfers lower bounds. `RankBound`, `MomentBound` and `Harmonic` prove the one-ballot guarantee. `Budget` uses a simulated single draw at any positive budget. `Dyadic` compares harmonic sums with the binary logarithm.
- `Assignment`, `Replay`, `Fresh` and `Conditional` establish the individual steps for arbitrary committees or finite samples listed above. `Voting.lean` combines the lower bounds and prints the declarations and their axiom dependencies.
