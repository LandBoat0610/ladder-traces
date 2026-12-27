import Init

/-!
The combinatorial part of the small-forcing argument, abstracted away from
the forcing language. The intended external universe is ZFC. `A` stands for
the ordinals below a regular uncountable cardinal, `S` for the old points of
cofinality omega, and `X` for the space of countable subsets. There is no
claim here that `A` is an implementation of the ordinals of a model of ZF.
-/

namespace Ladders

universe u v w z

/-- The ordinary club facts used in the argument. Closure properties are
stated as refinements, so a base for the filter also works. -/
structure ClubBase (A : Type u) (lt : A → A → Prop) where
  club : (A → Prop) → Prop
  asymmetric : ∀ {a b}, lt a b → lt b a → False
  meet : ∀ {c d}, club c → club d →
    ∃ e, club e ∧ ∀ a, e a → c a ∧ d a
  tail : ∀ a, ∃ c, club c ∧ ∀ b, c b → lt a b
  diagonal : ∀ f : A → A → Prop, (∀ v, club (f v)) →
    ∃ c, club c ∧ ∀ a, c a → ∀ v, lt v a → f v a

variable {A : Type u} {lt : A → A → Prop}

def Stationary (B : ClubBase A lt) (T : A → Prop) : Prop :=
  ∀ c, B.club c → ∃ a, T a ∧ c a

/-- The only use of the size bound on the index type. -/
def Small (B : ClubBase A lt) (J : Type v) : Prop :=
  ∀ f : J → A → Prop, (∀ j, B.club (f j)) →
    ∃ c, B.club c ∧ ∀ a, c a → ∀ j, f j a

/-- The external club filter on the countable-subset space. `up` is sup.
`hits` is the stationary lifting lemma; its proof in set theory is in the paper.
`decides` applies only to the specified ground-model observables. -/
structure Lift (B : ClubBase A lt) (S : A → Prop)
    (ground : (A → Prop) → Prop) (X : Type w) where
  up : X → A
  big : (X → Prop) → Prop
  hits : ∀ (T : A → Prop), (∀ a, T a → S a) → Stationary B T →
    ∀ d, big d → ∃ x, d x ∧ T (up x)
  decides : ∀ f, ground f →
    big (fun x => f (up x)) ∨ big (fun x => ¬ f (up x))

variable {B : ClubBase A lt} {S : A → Prop} {ground : (A → Prop) → Prop}
variable {X : Type w}

theorem avoid {T : A → Prop} (h : ¬ Stationary B T) :
    ∃ c, B.club c ∧ ∀ a, c a → ¬ T a := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro c hc
  apply Classical.byContradiction
  intro hempty
  exact hn ⟨c, hc, fun a ha ht => hempty ⟨a, ht, ha⟩⟩

/-- Every stationary ground-model fiber contains S modulo a nonstationary set. -/
theorem full_trace (L : Lift B S ground X) {f : A → Prop} (hf : ground f)
    (hs : Stationary B (fun a => S a ∧ f a)) :
    ∃ c, B.club c ∧ ∀ a, c a → S a → f a := by
  have hn : ¬ Stationary B (fun a => S a ∧ ¬ f a) := by
    intro hneg
    cases L.decides f hf with
    | inl h =>
      obtain ⟨_, hyes, _, hno⟩ := L.hits _ (fun _ p => p.1) hneg _ h
      exact hno hyes
    | inr h =>
      obtain ⟨_, hno, _, hyes⟩ := L.hits _ (fun _ p => p.1) hs _ h
      exact hno hyes
  obtain ⟨c, hc, ha⟩ := avoid hn
  exact ⟨c, hc, fun a hca hsa => Classical.byContradiction
    (fun hfa => ha a hca ⟨hsa, hfa⟩)⟩

/-- A row represents one fixed condition and one fixed coordinate. A row
is allowed to have no decided value at some points. -/
structure Row (lt : A → A → Prop) (S : A → Prop) (ground : (A → Prop) → Prop) where
  val : A → A → Prop
  unique : ∀ a v w, val a v → val a w → v = w
  regressive : ∀ a v, S a → val a v → lt v a
  fiber : ∀ v, ground (fun a => val a v)

def Agrees (r : Row lt S ground) (a b : A) : Prop :=
  ∀ v, r.val a v ↔ r.val b v

/-- Diagonal intersection handles the case of no stationary value fiber.
This is where the pressing-down argument is carried out. -/
theorem one_row (L : Lift B S ground X) (r : Row lt S ground) :
    ∃ c, B.club c ∧ ∀ a b, S a → c a → S b → c b → Agrees r a b := by
  by_cases hp : ∃ v, Stationary B (fun a => S a ∧ r.val a v)
  · obtain ⟨v, hv⟩ := hp
    obtain ⟨c, hc, he⟩ := full_trace L (r.fiber v) hv
    refine ⟨c, hc, ?_⟩
    intro a b sa ca sb cb w
    have av := he a ca sa
    have bv := he b cb sb
    constructor
    · intro aw
      exact (r.unique a v w av aw) ▸ bv
    · intro bw
      exact (r.unique b v w bv bw) ▸ av
  · have h : ∀ v, ∃ c, B.club c ∧ ∀ a, c a → ¬ (S a ∧ r.val a v) := by
      intro v
      exact avoid (fun hs => hp ⟨v, hs⟩)
    let f := fun v => Classical.choose (h v)
    obtain ⟨c, hc, hd⟩ := B.diagonal f (fun v => (Classical.choose_spec (h v)).1)
    have none : ∀ a, S a → c a → ∀ v, ¬ r.val a v := by
      intro a sa ca v hv
      exact (Classical.choose_spec (h v)).2 a
        (hd a ca v (r.regressive a v sa hv)) ⟨sa, hv⟩
    exact ⟨c, hc, fun a b sa ca sb cb v =>
      ⟨fun av => False.elim (none a sa ca v av),
       fun bv => False.elim (none b sb cb v bv)⟩⟩

variable {J : Type v}

/-- A single external club works for every row, including the undefined entries. -/
theorem synchronize (L : Lift B S ground X) (small : Small B J)
    (rows : J → Row lt S ground) :
    ∃ c, B.club c ∧ ∀ a b, S a → c a → S b → c b →
      ∀ j, Agrees (rows j) a b := by
  let h := fun j => one_row L (rows j)
  let f := fun j => Classical.choose (h j)
  obtain ⟨c, hc, he⟩ := small f (fun j => (Classical.choose_spec (h j)).1)
  exact ⟨c, hc, fun a b sa ca sb cb j =>
    (Classical.choose_spec (h j)).2 a b sa (he a ca j) sb (he b cb j)⟩

/-- At a point a, the union of all values decided by all conditions and
coordinates is strictly cofinal in a. This is a necessary, not a sufficient,
condition on the decision table for a name for a ladder system. -/
def Reaches (rows : J → Row lt S ground) (a : A) : Prop :=
  ∀ b, lt b a → ∃ j v, (rows j).val a v ∧ lt b v

/-- The points of possible cofinality in S form a nonstationary set. -/
theorem not_stationary (L : Lift B S ground X) (small : Small B J)
    (rows : J → Row lt S ground) :
    ¬ Stationary B (fun a => S a ∧ Reaches rows a) := by
  intro hs
  obtain ⟨c, hc, sync⟩ := synchronize L small rows
  obtain ⟨a, ⟨sa, _⟩, ca⟩ := hs c hc
  obtain ⟨d, hd, above⟩ := B.tail a
  obtain ⟨e, he, sub⟩ := B.meet hc hd
  obtain ⟨b, ⟨sb, reach⟩, eb⟩ := hs e he
  obtain ⟨cb, db⟩ := sub b eb
  obtain ⟨j, v, hv, av⟩ := reach a (above b db)
  exact B.asymmetric av ((rows j).regressive a v sa ((sync a b sa ca sb cb j v).mpr hv))

/-- Apply this with Q the cone below p and I the coordinate index, e.g. Nat.
No single q is required to decide a whole sequence. -/
theorem no_cofinal_table {Q : Type v} {I : Type z}
    (L : Lift B S ground X) (hs : Stationary B S) (small : Small B (Q × I))
    (rows : Q → I → Row lt S ground)
    (hit : ∀ a, S a → ∀ b, lt b a → ∃ q i v, (rows q i).val a v ∧ lt b v) :
    False := by
  apply not_stationary L small (fun j => rows j.1 j.2)
  intro c hc
  obtain ⟨a, sa, ca⟩ := hs c hc
  refine ⟨a, ⟨sa, ?_⟩, ca⟩
  intro b ba
  obtain ⟨q, i, v, hv, bv⟩ := hit a sa b ba
  exact ⟨(q, i), v, hv, bv⟩

/-- Equivalence class of a fixed point under the full decision table.
For forcing names this definition uses no external club as a parameter. -/
def Block (rows : J → Row lt S ground) (a b : A) : Prop :=
  S b ∧ ∀ j, Agrees (rows j) a b

theorem large_block (L : Lift B S ground X) (hs : Stationary B S)
    (small : Small B J) (rows : J → Row lt S ground) :
    ∃ a, S a ∧ ∃ c, B.club c ∧ ∀ b, S b → c b → Block rows a b := by
  obtain ⟨c, hc, sync⟩ := synchronize L small rows
  obtain ⟨a, sa, ca⟩ := hs c hc
  exact ⟨a, sa, c, hc, fun b sb cb => ⟨sb, sync a b sa ca sb cb⟩⟩

/-- Abstract correctness and totality of evaluation in a generic filter.
It is not assumed that a single condition decides an entire sequence. -/
def Reads {Q : Type v} {I : Type z} (rows : Q → I → Row lt S ground)
    (G : Q → Prop) (f : I → A → A) : Prop :=
  ∀ i a, S a → ∀ v, f i a = v ↔ ∃ q, G q ∧ (rows q i).val a v

/-- The SAME block works for all evaluations that read these rows. -/
theorem uniform_block {Q : Type v} {I : Type z}
    (L : Lift B S ground X) (hs : Stationary B S) (small : Small B (Q × I))
    (rows : Q → I → Row lt S ground) :
    ∃ a, S a ∧ (∃ c, B.club c ∧ ∀ b, S b → c b → Block (fun j : Q × I => rows j.1 j.2) a b) ∧
      ∀ G f, Reads rows G f → ∀ b, Block (fun j : Q × I => rows j.1 j.2) a b →
        ∀ i, f i b = f i a := by
  obtain ⟨a, sa, hc⟩ := large_block L hs small (fun j => rows j.1 j.2)
  refine ⟨a, sa, hc, ?_⟩
  intro G f read b hb i
  obtain ⟨q, hq, hv⟩ := (read i a sa (f i a)).mp rfl
  exact (read i b hb.1 _).mpr ⟨q, hq, (hb.2 (q, i) _).mp hv⟩

theorem no_read_ladder {Q : Type v} {I : Type z}
    (L : Lift B S ground X) (hs : Stationary B S) (small : Small B (Q × I))
    (rows : Q → I → Row lt S ground) (G : Q → Prop) (f : I → A → A)
    (read : Reads rows G f) :
    ¬ (∀ a, S a → ∀ b, lt b a → ∃ i, lt b (f i a)) := by
  intro cofinal
  apply no_cofinal_table L hs small rows
  intro a sa b ba
  obtain ⟨i, hi⟩ := cofinal a sa b ba
  obtain ⟨q, _, hv⟩ := (read i a sa (f i a)).mp rfl
  exact ⟨q, i, f i a, hv, hi⟩

#print axioms full_trace
#print axioms one_row
#print axioms synchronize
#print axioms not_stationary
#print axioms no_cofinal_table
#print axioms large_block
#print axioms uniform_block
#print axioms no_read_ladder

end Ladders
