# Ladder systems and small forcing over a choiceless weak extender model

[Read the six-page note (PDF)](paper/main.pdf) · [Typst source](paper/main.typ) · [中文介绍](README.zh-CN.md) · [What Lean checks](FORMALIZATION.md)

**Research draft for review.** This note gives a conditional answer to the existence part of [Dmytro Taranovsky's MathOverflow question 469516](https://mathoverflow.net/questions/469516/weak-extender-models-for-supercompactness-without-choice). It uses the model and large-cardinal results of the Berkeley Inner Model Theory Group's [*A canonical model of set theory*](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf) (26 December 2026). It does not construct a new inner model or claim priority.

## Statement

Let $V$ satisfy ZFC, let $N$ be an inner model of ZF, let $\mu$ be regular uncountable in $V$, and let $S$ consist of the ordinals below $\mu$ of countable cofinality in $V$. Suppose $S\in N$ and no subset of $S$ in $N$ splits $S$ into two sets stationary in $V$.

If $\mathbb P\in N$ has external size less than $\mu$, then no $N$-generic extension by $\mathbb P$ has a ladder system on $S$, even one using new ladders. More precisely, a condition forcing a sequence of fewer than $\mu$ regressive functions on $S$ already forces each to be constant on a common ground-model subset of $S$ containing $S$ modulo the external nonstationary ideal. The constants may depend on the generic.

The key observation is that one condition need not decide an entire ladder. Synchronize the **partial** decisions, one condition and one coordinate at a time. Equality of the entire decision table with the table at a fixed point then defines a large set in $N$ without putting the external club into $N$.

## Application and limitations

Assuming a proper class of supercompacts and an extendible $\kappa$ in $V$, the cited preprint supplies the hypotheses for the same $N$ that satisfies the weak extender requirement. No set forcing over $N$ restores choice. In each extension, even the old order-type-$\omega$ subsets of each sufficiently large ordinal are not well-orderable. The threshold depends on the forcing. This is not a statement about class forcing or a consistency proof from a single supercompact.

Sections 5–6 address rank embeddings and matching measure traces under additional hypotheses. They do not claim a general transfer theorem from the two trace conditions alone. See [related work and precise dependencies](SOURCES.md).

## Reproduce

With Lean 4.12.0 on `PATH`, run these commands in the repository root. No Mathlib or Lake build is needed.

```sh
lean -DwarningAsError=true Ladders.lean
lean -DwarningAsError=true Projection.lean
```

Alternatively, `python3 check.py` checks the Lean version, runs both files and audits the printed dependencies. For the paper, with Typst 0.15.2:

```sh
typst compile paper/main.typ paper/main.pdf
```

The Lean development is **partial**: it verifies the abstract decision-table and ultrafilter projection arguments. It does not formalize forcing, the ZF inner model or the relative consistency result.

## Status and attribution

Generative AI was used substantially to develop the arguments, draft the note and write the Lean code. This is an unsigned working draft, not an independently refereed publication. Corrections, references to prior proofs and comments on the forcing interpretation are welcome. Please identify the version and theorem when reporting an issue.
