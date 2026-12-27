// Typst 0.15.2. No external packages or fonts required.
// Leave blank for the unsigned research draft. Supply only an authorized byline.
#let byline = ""
#set document(title: "Ladder systems and small forcing over a choiceless weak extender model", author: byline, date: none)
#set page(paper: "us-letter", margin: (x: 31mm, top: 25mm, bottom: 25mm),
  header: context if counter(page).get().first() > 1 [
    #set text(size: 9pt)
    #smallcaps[Ladder systems and small forcing] #h(1fr) #counter(page).display("1")
    #v(3pt)#line(length: 100%, stroke: 0.38pt)
  ], footer: context if counter(page).get().first() == 1 [#align(center)[1]])
#set text(font: "Libertinus Serif", size: 11.9pt, lang: "en", fill: rgb("#16191c"))
#set par(justify: true, leading: 0.65em, spacing: 0.8em)
#show math.equation.where(block: true): set block(above: 6pt, below: 6pt)
#let sec(num,body) = block(above: 13pt,below: 8pt)[#align(center)[#text(size: 13pt,weight: "semibold")[#num. #smallcaps(body)]]]
#let th(n,body) = block(above: 9pt,below: 7pt)[#strong(n) #emph(body)]
#let pr = [#emph[Proof.]]
#let qed = [#h(1fr)$square.stroked$]
#let forcing = math.bb("P")
#let cf = math.op("cf")
#let otp = math.op("otp")
#let dom = math.op("dom")
#let check(y) = math.accent(y, "\u{030C}")
#let pk(arg) = $P_kappa (#arg)$
#let pv(arg) = $P_kappa^V (#arg)$
#let POW = math.cal("P")
#let sub = math.subset.eq
#let muP = $mu_(forcing)$
#let refurl(url,body) = link(url,text(fill: rgb("#174e77"),body))
#let CM = "https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf"
#let MO = "https://mathoverflow.net/questions/469516/weak-extender-models-for-supercompactness-without-choice"
#let ref(label,body) = block(above: 4.7pt,below: 4.7pt)[#grid(columns:(3.45em,1fr),[ #strong([\[#label\]]) ],body)]

#align(center)[
  #set par(leading: 0.47em)
  #text(size: 18.5pt,weight: "semibold")[Ladder systems and small forcing over a\ choiceless weak extender model]
  #if byline != "" [#v(5pt)#text(size: 12pt)[#byline]]
  #v(6pt)#text(size: 10.6pt)[Research note $dot.c$ 27 December 2026 $dot.c$ Draft for review]
]
#v(4pt)
#block(inset: (x: 14pt))[
  #set text(size:10.6pt)
  *Abstract.* Let $N$ be an inner model of ZF and let $S$ consist of the points of cofinality $omega$ below an uncountable regular cardinal $mu$ of the ambient ZFC universe. Suppose $S$ belongs to $N$ and is not split into two stationary sets by any set in $N$. For forcing in $N$ of external size less than $mu$, a name for fewer than $mu$ regressive functions on $S$ admits a common ground-model set containing $S$ modulo the nonstationary ideal on which each function is constant. Thus no such extension admits a ladder system on $S$, even with new ladders. Applied to the canonical model of the Berkeley Inner Model Theory Group, this gives a conditional affirmative answer to the existence question of Taranovsky. The large-cardinal input comes entirely from that preprint.
]
#sec(1)[Introduction]
Taranovsky \[T\] asks whether a weak extender model for supercompactness can fail choice in every set-generic extension, with its old sets of small subsets of sufficiently large ordinals remaining non-well-orderable. The distinction between a set and a class of forcing conditions is essential: a class iteration is used in \[CM, Theorem 3.11\] to obtain choice. We treat set forcing only.

Throughout, $V models "ZFC"$ and $N$ is a transitive inner model of ZF with all ordinals. We write $N_alpha=N inter V_alpha$. Unless qualified, sizes, stationarity and clubs are computed in $V$. A statement about all $N$-generic extensions refers to the forcing relation in $N$; it does not require the generic to be generic over $V$.

#th[Theorem 1.1.][Assume a proper class of supercompact cardinals and an extendible cardinal $kappa$ in $V$, and use the results of \[CM\] specified in §4. There is an inner model $N models "ZF"$ such that:]
1. For every $lambda>kappa$ there is a normal fine $kappa$-complete ultrafilter $U$ on $pv(lambda)$ with $pv(lambda) inter N in U$ and $U inter N in N$.
2. For every set forcing $forcing in N$, every $N$-generic extension by $forcing$ fails choice. For every ordinal $lambda >= muP = max(omega_1^V,(|forcing|^V)^+)$, the old set $(pk(lambda))^N$ is not well-orderable there. Even its subfamily of sets of order type $omega$ is not well-orderable.

These are sufficient hypotheses, not a reduction to a single supercompact. Section 5 gives precise transfer statements for this model, including a way of matching internal embeddings with the external measures.

#v(4pt)
#text(size:10pt)[_2020 Mathematics Subject Classification._ 03E25, 03E35, 03E55.\ _Key words._ Ladder systems, stationary sets, weak extender models, choice.]

#pagebreak()
#sec(2)[Stationary traces and partial regressive functions]
Fix an uncountable regular $mu$ and put $S=S_omega^mu={alpha<mu:cf(alpha)=omega}$. This is a stationary subset of $mu$. We say that $S$ is *unsplit over* $N$ if $S in N$ and, for every $A sub S$ in $N$, either $A$ or $S without A$ is nonstationary in $V$. This describes the external club filter on the ground-model algebra; it is not a claim about every subset of $S$ in $V$.

#th[Lemma 2.1.][Suppose $N$ is closed under countable sequences from $V$ and every subset of $P_(omega_1) (mu)$ in $N$ either contains a $V$-club or is disjoint from one. Then $S$ is unsplit over $N$.]

#pr Countable closure gives agreement on $P_(omega_1) (mu)$ and $S$. For $A sub S$ put
$ A^* = {x in P_(omega_1) (mu) : sup x in A}. $
Here the domain includes all at most countable subsets, not only those of order type $omega$. We recall why stationarity of $A$ in $V$ implies stationarity of $A^*$ there.

Let $C$ be any club of countable subsets, unbounded under inclusion and closed under unions of increasing $omega$-chains. In $V$ choose an inclusion-preserving map $F:[mu]^(<omega) -> C$ satisfying $s sub F(s)$, by induction on the size of a finite set $s$, extending the union of the previously chosen values for its proper subsets. The ordinals $alpha<mu$ such that $F(s) sub alpha$ for every finite $s sub alpha$ form a club: closure is immediate, and unboundedness follows by closing an initial segment under $F$ in countably many steps, using regularity. Choose such an $alpha in A$. If $s_n$ are the finite initial sets of a cofinal $omega$-sequence in $alpha$, then $union_(n<omega) F(s_n)$ belongs to $C$ and has supremum $alpha$.

If $A in N$, then $A^* in N$. When $A$ is stationary the dichotomy therefore makes $A^*$ contain a club. This cannot hold for both $A$ and $S without A$, since their lifts are disjoint. #qed

#th[Lemma 2.2.][Suppose $S$ is unsplit over $N$. Let $f$ be a partial regressive function on $S$ with all its value fibers in $N$. There is a $V$-club $C sub mu$ such that on $S inter C$ the function is either nowhere defined or everywhere defined with one constant value.]

#pr If a value fiber is stationary, its complement in $S$ is nonstationary, giving the second alternative. Otherwise for each $xi<mu$ choose in $V$ a club $C_xi$ missing the fiber of $xi$. The diagonal intersection
$ {alpha<mu : forall xi<alpha quad alpha in C_xi} $
is club and misses the domain by regressivity. #qed

In particular, fewer than $mu$ such functions have a common club of this kind by intersection in $V$. Neither the sequence of functions nor the club has to lie in $N$. This is the usual pressing-down argument, with the additional unsplitting hypothesis fixing the whole trace of each row.

#strong[On the role of choice.] Taking the diagonal intersection uses a choice of clubs in $V$, not in $N$. We make no assumption that a subset of $mu$ which is stationary as computed by $N$ is stationary in $V$. The implication needed here runs from external stationarity to a conclusion about traces of ground-model sets.

#pagebreak()
#sec(3)[Deciding coordinates on a common set]
Call $B sub S$ *large* if $S without B$ is nonstationary in $V$. In this section assume only that $S$ is unsplit over $N$. Let $forcing in N$ be a set forcing with $|forcing|^V<mu$.

#th[Theorem 3.1 (uniform decision).][Let $p in forcing$ force over $N$ that $⟨dot(f)_i:i<gamma⟩$ is a sequence of regressive functions on $check(S)$, where $gamma<mu$ is an ordinal. There is a large set $B in N$ such that $p$ forces each of these functions to be constant on $check(B)$. The set $B$ is independent of the generic; the constants need not be.]

#pr Use a single name for the sequence, with $dot(f)_i$ denoting evaluation at $check(i)$. For $q <= p$ and $i<gamma$ form a partial function $r_(q,i)$ on $S$ by
$ r_(q,i) (alpha)=xi quad arrow.l.r.double quad q forces_N dot(f)_i (check(alpha))=check(xi). $
The forcing relation in ZF is definable, so the table is in $N$. Each row is single-valued and regressive. Its value fibers belong to $N$. Apply Lemma 2.2 and intersect the resulting clubs for all pairs $(q,i)$; there are fewer than $mu$ such pairs externally. On the resulting $S inter C$, even the pattern of undefined entries is constant.

Choose $a in S inter C$. Define in $N$, without the parameter $C$,
$ B={b in S : forall q <= p quad forall i<gamma quad r_(q,i) (b) asymp r_(q,i) (a)}. $
Here $asymp$ means that both entries are undefined, or both are defined with the same value. Then $S inter C sub B$. For each fixed $i$, conditions deciding the ordinal value at $a$ are dense below $p$. Any such condition decides the same value at each $b in B$. Thus $p$ forces the asserted constancy. No condition deciding the entire sequence is required. #qed

#th[Corollary 3.2.][No $N$-generic extension by $forcing$ contains a sequence $⟨c_alpha:alpha in S⟩$ with each $c_alpha:omega -> alpha$ cofinal.]

#pr A condition forcing such a sequence would give the regressive functions $f_n (alpha)=c_alpha (n)$. Apply Theorem 3.1 and take $a<b$ in the common large set. The two sequences would agree at every coordinate. A sequence of elements of $a$ cannot be cofinal in the larger limit ordinal $b$. #qed

The same argument works for every fixed ordinal length $gamma<mu$. In fact, for any table of the indicated size, the set of points in $S$ at which all possible decided values together are cofinal is nonstationary. Otherwise take two such points $a<b$ in the common club. Every possible value at $b$ would also be a value at $a$, hence less than $a$. This version does not mention a generic filter and is the obstruction checked in the companion Lean file.

#strong[Sharpness for this ladder assertion.] The poset $mu^(<omega)$ of finite sequences in $mu$, ordered by end extension, belongs to $N$ and has external size $mu$. Its generic union enumerates $mu$. From that enumeration choose, recursively and uniformly in $alpha in S$, the successive record highs among values below $alpha$. They form a cofinal $omega$-sequence in $alpha$. This says nothing about well-ordering every old family at the endpoint.

#pagebreak()
#sec(4)[Application to the canonical model]
#strong[The fixed ground model.] Take $N$ from \[CM, Definition 2.2\]. The inputs here are its closure under countable sequences (Proposition 2.4), the restriction of the external club filter to an ultrafilter (Theorem 2.8), and the weak extender theorem (Definition 3.5 and Theorem 3.7). We use these results as stated, not the invariance of the theory of a model recomputed after forcing. In particular, $N[G]$ is not being identified with the canonical model computed in an outer universe.

#emph[Proof of Theorem 1.1(2).] For $forcing in N$ take $mu=muP$ as on page 1. This is regular uncountable in $V$, and Lemma 2.1 applies. For $alpha in S$ put
$ L_alpha={a sub alpha : otp(a)=omega, quad sup a=alpha}. $
The family belongs to $N$ and all its members are nonempty by countable closure. For $lambda>=mu$ its union is contained in the old set of subsets of $lambda$ of order type $omega$, hence in $(pk(lambda))^N$. A well-order of either old set would select the least element of every $L_alpha$. Taking increasing enumerations would contradict Corollary 3.2. Thus AC fails. The argument does not assume preservation of $kappa$. Conversely, no threshold can work simultaneously for all forcings, since any one fixed nonempty old set can be enumerated by forcing with finite sequences from that set. #qed

#emph[Proof of Theorem 1.1(1).] Fix $tau>lambda>kappa$. By \[CM\] there is a normal fine $kappa$-complete ultrafilter $D$ on $I=pv(N_tau)$ with
$ I_0=(pk(N_tau))^N in D, quad D inter N in N. $
In this formula the internal notion of smallness is the rank norm of \[CM\]: a nonempty small set is a surjective image of some $V_beta^N$ with $beta<kappa$. In $V$ the corresponding norm agrees with ordinary smallness since $kappa$ is inaccessible. Thus $I_0 sub I inter N$; equality is not needed. For subsets of ordinals, however,
$ Y=(pk(lambda))^N=N inter pv(lambda), $
because external size below $kappa$ implies order type below $kappa$, and a set of ordinals in $N$ has its increasing enumeration in $N$. The reverse implication follows from external inaccessibility.

Let $r(sigma)=sigma inter lambda$ and $U=r_* D$. Fineness and $kappa$-completeness follow by pullback. A regressive function on the target pulls back to a regressive function on the source, proving normality. Since $r[I_0] sub Y$, we have $Y in U$. For the trace, use
$ U inter N={A in POW^N (Y) : (r ↾ I_0)^(-1)[A] in D inter N} in N. $
Indeed $r ↾ I_0$ belongs to $N$, restricting preimages to $I_0$ preserves membership in $D$, and every $A in U inter N$ is contained in $Y$ by transitivity. #qed

Part (2) uses no extendibility after the two hypotheses of Lemma 2.1 have been obtained. The role of the extendible in Theorem 1.1 is to obtain part (1) in this very same model.

#pagebreak()
#sec(5)[Rank embeddings and their measure traces]
We specify what is meant by absorption here. Take an extendible $delta$ of $V$. By \[CM, Theorems 3.6–3.7\], $N$ has $delta$-cover and $delta$-approximation for the rank norm. Every externally small subset of $N$ is covered by an internally small set in $N$, and any $A sub N$ with $A inter b in N$ for all internally small $b in N$ belongs to $N$. Here “small” is relative to $delta$.

#th[Lemma 5.1 (restriction; cf. CM, Theorems 3.8–3.9).][If $theta$ is inaccessible and $i:V_(theta+omega) -> V_zeta$ is elementary with inaccessible critical point $rho$ satisfying $delta<rho<theta$, then $i(N_theta)=N_(i(theta))$ and $e=i ↾ N_theta$ belongs to $N$.]

#pr Put $theta'=i(theta)$. The extra ranks ensure that $theta'$ is inaccessible in $V$. For each inaccessible $nu>delta$, $N_nu$ is a ZF inner model of $V_nu$: replacement uses satisfaction for the set $N_nu$ in $N$ and the external regularity and strong limit property of $nu$ to bound ranks. The cover and approximation properties localize there. For cover intersect a cover with a rank segment bounding the original set. For approximation truncate each test set at a rank bounding the candidate. Smallness is hereditary for subsets in the model, and a smallness witness for a bounded set can be taken below $nu$.

Consequently $i(N_theta)$ and $N_(theta')$ have these properties in $V_(theta')$, by elementarity and localization. They agree below $rho$, since $i$ fixes $V_rho$ pointwise. In particular they agree on $H(delta^+)$, so the uniqueness theorem \[CM, Theorem 3.8\] gives equality. Thus $e:N_theta -> N_(theta')$ is elementary.

To approximate its graph fix an internally small $b in N$ and set $A=dom(b) inter N_theta$, using first coordinates of ordered pairs in $b$. If $A$ is nonempty take in $N$ a surjection $f:V_beta^N -> A$ with $beta<delta$. As $|A|^V<delta$ and $theta$ is regular, $f in N_theta$. Thus $i(f) in N_(theta')$, and
$ e ↾ A={(f(t),i(f)(t)):t in V_beta^N} in N $
since $i(t)=t$. This computes $e inter b$ in $N$, also trivially when $A$ is empty. Approximation gives $e in N$. #qed

#strong[Matching witnesses.] For extendibles $delta<kappa$ and $lambda>kappa$ choose an inaccessible $theta>lambda+omega$ and an extendibility witness $i$ as above with $rho=kappa$ and $i(kappa)>theta$. Here and below we assume arbitrarily large inaccessibles, as in Theorem 1.1. Restricting $e$ to smaller ranks shows that $kappa$ remains extendible in the rank-embedding sense of \[DGK, Definition 4.1\]. The seed $s=i[lambda]=e[lambda]$ belongs to $N_(theta')$ and has order type $lambda<i(kappa)$. Hence $s in e(Y)$ for $Y$ as in §4. The normal fine $kappa$-complete measure $U={A sub pv(lambda):s in i(A)}$ therefore satisfies
$ Y in U, quad U inter N={A in POW^N (Y):s in e(A)} in N. $
Normality follows since every point of the seed is in the range of $i$. No general Łoś theorem in ZF is invoked.

#pagebreak()
#sec(6)[Scope and related work]
The argument belongs to the small-forcing tradition of Lévy and Solovay \[LS\]. Larson and Shelah \[LaSh, Theorem 3.1\] study stationary splitting from ladder systems under weak choice assumptions. Here the ground-model fibers are tested for stationarity in the outer ZFC universe. This avoids assuming dependent choice in the extension. Compare the pullback of stationary partitions in \[DGK, Theorem 3.5\] and the use of the $omega$-club filter in \[BLS, Lemma 3.1\]. The class forcing of \[BLS, Theorem 1.16\] is outside the scope of Theorem 3.1.

The unforceability of choice alone is not a new phenomenon; see, for instance, the discussion of the Chang model in \[U, §4\]. Here the point is its coexistence with the weak extender requirement of \[T\] in the *same* model. The construction and its large-cardinal strength come from \[CM\]. We do not assert priority for the individual consequences.

Under a proper class of extendibles, §5 also supplies supercompactness in the sense of \[HK, Definition 3.10\] for each such $kappa$ above another extendible. Indeed, given $eta>kappa$, take $theta>eta+omega$ there. If $g in N$ maps $N_eta$ into $N_(theta')$, then $g in N_(theta')$: its range has bounded rank by external inaccessibility of $theta'$. Together with §4 this gives the broad consistency conclusion asked for in \[DGK, Question 5.2\], conditional on \[CM\]. It does not resolve the single-supercompact bound in \[HK, Question 3.11\], or establish an absorption principle for arbitrary models satisfying only the two trace conditions.

#text(size:10.1pt)[*Disclosure.* Generative AI was used substantially in developing the arguments, drafting the text and writing the companion Lean files. Those files check abstract combinatorial and projection lemmas, not the forcing interpretation, the construction of $N$ or the full consistency statement. This unsigned draft has not undergone independent expert review.]

#v(4pt)
#align(center)[#text(size: 13pt, weight: "semibold")[#smallcaps[References]]]
#block[
  #set text(size: 10.35pt)
  #set par(leading: 0.49em, justify: false)
  #ref[BLS][D. Blue, P. Larson and G. Sargsyan. _The failure of square at all uncountable cardinals is weaker than a Woodin limit of Woodin cardinals._ #refurl("https://arxiv.org/abs/2602.13077")[arXiv:2602.13077] (2026).]
  #ref[CM][Berkeley Inner Model Theory Group. #refurl(CM)[_A canonical model of set theory._] Preprint dated 26 December 2026, pp. 3–4 and 16–18.]
  #ref[DGK][H. Duncan, G. Goldberg and A. Karagila. _Large cardinals, small violations of choice._ #refurl("https://arxiv.org/abs/2611.05140")[arXiv:2611.05140] (2026).]
  #ref[HK][Y. Hayut and A. Karagila. #refurl("https://arxiv.org/abs/1805.02533")[Critical cardinals.] _Israel J. Math._ *236* (2020), 449–472.]
  #ref[LaSh][P. Larson and S. Shelah. #refurl("https://arxiv.org/abs/1003.2477")[Splitting stationary sets from weak forms of choice.] _Math. Log. Q._ *55* (2009), 299–306.]
  #ref[LS][A. Lévy and R. M. Solovay. #refurl("https://doi.org/10.1007/BF02771612")[Measurable cardinals and the continuum hypothesis.] _Israel J. Math._ *5* (1967), 234–248.]
  #ref[T][D. Taranovsky. #refurl(MO)[Weak extender models for supercompactness without choice.] MathOverflow, question 469516 (2024).]
  #ref[U][T. Usuba. #refurl("https://arxiv.org/abs/1904.00895")[Choiceless Löwenheim–Skolem property and uniform definability of grounds.] _Advances in Mathematical Logic_, Springer Proc. Math. Stat. *369* (2021), 161–179.]
]
