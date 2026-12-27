# What the Lean code proves

Both files use `import Init` only. They can be checked separately with the pinned Lean version. The assumptions below are theorem arguments, not added kernel axioms. Counting the printed axioms alone cannot tell you whether the assumptions apply to the intended model.

## Decision tables — [Ladders.lean](Ladders.lean)

| Item | Intended interpretation | Status |
|---|---|---|
| `ClubBase` | Clubs on a regular uncountable ordinal, asymmetric order, intersections, tails, diagonal intersection | Input structure |
| `Stationary`, `Small` | Meeting every club; intersections over the index type have club refinements | Defined; size-to-intersection implication is external |
| `Lift.hits` | Stationarity lifts to countable subsets along `sup` | Input, proved on paper in Lemma 2.1 |
| `Lift.decides` | The club filter decides the lifted ground-model predicates | Input, using the Berkeley preprint in the application |
| `full_trace` | A stationary observable contains all of S on a club | Proved |
| `Row` | Partial single-valued regressive relation with observable fibers | Input; in the paper these are forcing decisions |
| `one_row`, `synchronize` | Lemma 2.2 and simultaneous agreement, including undefined entries | Proved by diagonal intersection and refinement |
| `large_block`, `uniform_block` | A common block defined by equality of decision tables; all compatible readings are constant there | Proved; `Reads` specifies how a filter reads a value |
| `not_stationary`, `no_cofinal_table`, `no_read_ladder` | The possible values cannot be strictly cofinal on a stationary part of S, and a compatible reading cannot give ladders | Proved |

Strict cofinality uses `∀ b < a, ∃ v, b < v` among values at `a`. All points in the application are limit ordinals. `Reads` means that a value is read exactly when some condition in the chosen filter decides it. The theorem does not posit a condition deciding a whole sequence, or a chosen selector in the ground model.

**Outside Lean:** construction of the club base from ordinal set theory, the lifting lemma, the forcing language and forcing theorem, definability of the equality block in the inner model, actual pairing of conditions with coordinates of a name, and the deduction from a well-order to a ladder system. `Classical.choice` is available in the ambient metatheory; the proof does not model choice or its failure inside `N`.

## Projection — [Projection.lean](Projection.lean)

The code proves preservation of the ultrafilter laws, completeness for a given index type, fineness, normality in the regressive-function formulation, concentration, and the pointwise trace formula. For normality, the inclusion of target labels must be injective and the membership predicates commute with projection. For the trace calculation, `closed` means restricted preimages are internal and `correct` says the supplied trace agrees on internal predicates.

The set-theoretic proof of these assumptions and separation in `N`, the construction of the measure and the embeddings, and the large-cardinal results of the paper are not machine checked. The Lean files do **not** assert that there is a model of ZF with any of these properties.

## Audit

`python3 check.py` invokes Lean with warnings treated as errors, checks the set of reports emitted by `#print axioms`, and rejects dependencies beyond `propext`, `Classical.choice`, and `Quot.sound`. See [the recorded output](verification.txt). This is a reproducibility aid, not a proof of the metatheory, a separate kernel implementation, or a substitute for reading the statements.
