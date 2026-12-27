import Init

/-!
A predicate-level proof of the measure projection in the paper. This file
does not define an inner model, or infer a separation schema for one.
`old` indicates which target predicates are represented in the submodel;
`trace` evaluates the given source trace on restricted preimages.
-/

namespace Projection

universe u v w z t

abbrev Family (X : Type u) := (X → Prop) → Prop

structure Ultra {X : Type u} (D : Family X) : Prop where
  top : D (fun _ => True)
  proper : ¬ D (fun _ => False)
  mono : ∀ {a b}, D a → (∀ x, a x → b x) → D b
  inter : ∀ {a b}, D a → D b → D (fun x => a x ∧ b x)
  decides : ∀ a, D a ∨ D (fun x => ¬ a x)

variable {X : Type u} {Y : Type v} {A : Type w} {B : Type z}
variable {D : Family X}

def push (r : X → Y) (D : Family X) : Family Y :=
  fun p => D (fun x => p (r x))

def Complete (J : Type t) (D : Family X) : Prop :=
  ∀ f : J → X → Prop, (∀ j, D (f j)) → D (fun x => ∀ j, f j x)

def Fine (mem : A → X → Prop) (D : Family X) : Prop :=
  ∀ a, D (mem a)

/-- Normality in the regressive function formulation. -/
def Normal (mem : A → X → Prop) (D : Family X) : Prop :=
  ∀ f : X → A, D (fun x => mem (f x) x) → ∃ a, D (fun x => f x = a)

theorem push_ultra (r : X → Y) (h : Ultra D) : Ultra (push r D) where
  top := h.top
  proper := h.proper
  mono := fun ha sub => h.mono ha (fun x => sub (r x))
  inter := fun ha hb => h.inter ha hb
  decides := fun a => h.decides (fun x => a (r x))

theorem push_complete (r : X → Y) {J : Type t} (h : Complete J D) :
    Complete J (push r D) := by
  intro f hf
  exact h (fun j x => f j (r x)) hf

variable {src : A → X → Prop} {dst : B → Y → Prop} {r : X → Y} {incl : B → A}

/-- In the application `incl` includes the ordinals below lambda in N_tau,
and `compat` says that r is intersection with lambda. -/
theorem push_fine (h : Ultra D) (fine : Fine src D)
    (compat : ∀ b x, dst b (r x) ↔ src (incl b) x) : Fine dst (push r D) := by
  intro b
  exact h.mono (fine (incl b)) (fun x hx => (compat b x).mpr hx)

theorem push_normal (h : Ultra D) (normal : Normal src D)
    (inj : ∀ b c, incl b = incl c → b = c)
    (compat : ∀ b x, dst b (r x) ↔ src (incl b) x) : Normal dst (push r D) := by
  intro f hf
  have reg : D (fun x => src (incl (f (r x))) x) :=
    h.mono hf (fun x hx => (compat _ x).mp hx)
  obtain ⟨a, ha⟩ := normal (fun x => incl (f (r x))) reg
  have ex : ∃ x, incl (f (r x)) = a := by
    apply Classical.byContradiction
    intro hn
    exact h.proper (h.mono ha (fun x hx => hn ⟨x, hx⟩))
  obtain ⟨x, hx⟩ := ex
  exact ⟨f (r x), h.mono ha (fun y hy => inj _ _ (hy.trans hx.symm))⟩

theorem push_concentrates (h : Ultra D) {I₀ : X → Prop} {Y₀ : Y → Prop}
    (full : D I₀) (maps : ∀ x, I₀ x → Y₀ (r x)) : push r D Y₀ :=
  h.mono full maps

/-- For old target predicates, restrict the pullback to the internal source
domain before consulting the trace. The two hypotheses after `full` are
the precise uses of internality of this preimage and correctness of the trace. -/
theorem trace_formula (h : Ultra D) {I₀ : X → Prop} (full : D I₀)
    (old : Family Y) (internal trace : Family X)
    (closed : ∀ p, old p → internal (fun x => I₀ x ∧ p (r x)))
    (correct : ∀ b, internal b → (trace b ↔ D b)) (p : Y → Prop) :
    (old p ∧ push r D p) ↔ (old p ∧ trace (fun x => I₀ x ∧ p (r x))) := by
  constructor
  · intro hp
    exact ⟨hp.1, (correct _ (closed p hp.1)).mpr (h.inter full hp.2)⟩
  · intro hp
    exact ⟨hp.1, h.mono ((correct _ (closed p hp.1)).mp hp.2) (fun _ hx => hx.2)⟩

#print axioms push_ultra
#print axioms push_complete
#print axioms push_fine
#print axioms push_normal
#print axioms push_concentrates
#print axioms trace_formula

end Projection
