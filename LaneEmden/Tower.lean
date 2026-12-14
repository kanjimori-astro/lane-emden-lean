module

public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! A tower inside a single ambient differential field Ω.
The base k represents the constants. All extensions are intermediate fields
of Ω/k, so the same differential operator acts at every level. -/
namespace LaneEmden
open IntermediateField
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
noncomputable section

abbrev FieldOver (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω] :=
  IntermediateField k Ω

def Closed (D : Derivation k Ω Ω) (M : FieldOver k Ω) :=
  ∀ x ∈ M, D x ∈ M

def extend (M : FieldOver k Ω) (t : Ω) : FieldOver k Ω :=
  M ⊔ IntermediateField.adjoin k {t}

def Allowed (D : Derivation k Ω Ω) (M : FieldOver k Ω) (t : Ω) : Prop :=
  IsAlgebraic M t ∨ D t ∈ M ∨ (t ≠ 0 ∧ D t / t ∈ M)

/-- Definition 1.43. Inductive construction gives exactly finite towers. -/
inductive Tower (D : Derivation k Ω Ω) (B : FieldOver k Ω) : FieldOver k Ω → Prop
  | start (closed : Closed D B) : Tower D B B
  | step {M : FieldOver k Ω} (prev : Tower D B M) (t : Ω)
      (h : Allowed D M t) (closed : Closed D (extend M t)) : Tower D B (extend M t)

variable {D : Derivation k Ω Ω} {B M T : FieldOver k Ω} {u v x : Ω}

theorem Tower.le (h : Tower D B T) : B ≤ T := by
  induction h with
  | start => exact le_rfl
  | step _ _ _ _ ih => exact le_trans ih le_sup_left

theorem Tower.closed (h : Tower D B T) : Closed D T := by
  cases h with
  | start hc => exact hc
  | step _ _ _ hc => exact hc

theorem Closed.scale (h : Closed D M) (hx : x ∈ M) : Closed (x • D) M := by
  intro z hz
  exact M.mul_mem hx (h z hz)

/-- Lemma 5.16. Rescale d/dξ to ξ d/dξ and insert the constant field.
The hypothesis D x = 1 also entails x ≠ 0. -/
theorem Tower.rescale (hx : D x = 1)
    (h : Tower D (IntermediateField.adjoin k {x}) T) :
    Tower (x • D) ⊥ T := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    exact zero_ne_one hx
  have hxbase := mem_adjoin_simple_self k x
  induction h with
  | start hc =>
    have base : Closed (x • D) (⊥ : FieldOver k Ω) := by
      intro z hz
      obtain ⟨c, rfl⟩ := mem_bot.mp hz
      rw [Derivation.map_algebraMap]
      exact zero_mem _
    have ok : Allowed (x • D) (⊥ : FieldOver k Ω) x := by
      refine Or.inr (Or.inr ⟨hx0, ?_⟩)
      rw [smul_apply, smul_eq_mul, hx, mul_one, div_self hx0]
      exact one_mem _
    have hclose : Closed (x • D) (extend (⊥ : FieldOver k Ω) x) := by
      simpa [extend] using hc.scale hxbase
    simpa [extend] using Tower.step (Tower.start base) x ok hclose
  | @step M prev t ok hc ih =>
    have hxm : x ∈ M := prev.le hxbase
    have hxe : x ∈ extend M t := (show M ≤ extend M t from le_sup_left) hxm
    refine Tower.step ih t ?_ (hc.scale hxe)
    rcases ok with ha | hp | ⟨ht, he⟩
    · exact Or.inl ha
    · exact Or.inr (Or.inl (M.mul_mem hxm hp))
    · refine Or.inr (Or.inr ⟨ht, ?_⟩)
      rw [smul_apply, smul_eq_mul, mul_div_assoc]
      exact M.mul_mem hxm he

def phaseField (M : FieldOver k Ω) (u v : Ω) :=
  M ⊔ IntermediateField.adjoin k {u, v}

/-- Definition 5.3, including stability of M(u,v). -/
structure AB (D : Derivation k Ω Ω) (M : FieldOver k Ω) (u v : Ω) : Prop where
  closed : Closed D (phaseField M u v)
  indep : AlgebraicIndependent M ![u, v]
  stable : ∀ W : Submodule M Ω, FiniteDimensional M W →
    (∀ w ∈ W, w ∈ phaseField M u v) → (∀ w ∈ W, D w ∈ W) → ∀ w ∈ W, w ∈ M

/-- Package the two one-step implications. The proof of this structure
is stepLemmas in TransStep.lean. -/
structure StepLemmas (D : Derivation k Ω Ω) (u v : Ω) : Prop where
  algebraic : ∀ (M : FieldOver k Ω) (t : Ω), Closed D M → AB D M u v →
    IsAlgebraic M t → Closed D (extend M t) → AB D (extend M t) u v
  transcendental : ∀ (M : FieldOver k Ω) (t : Ω), Closed D M → AB D M u v →
    Transcendental M t → (D t ∈ M ∨ (t ≠ 0 ∧ D t / t ∈ M)) →
    Closed D (extend M t) → AB D (extend M t) u v

/-- Induction for Theorem 5.15. See Tower.preserveAB for the assembled proof. -/
theorem Tower.propagate (h : Tower D B T)
    (steps : StepLemmas D u v) (base : AB D B u v) : AB D T u v := by
  induction h with
  | start => exact base
  | @step M prev t ok hc ih =>
    by_cases ha : IsAlgebraic M t
    · exact steps.algebraic M t prev.closed ih ha hc
    · exact steps.transcendental M t prev.closed ih ha (ok.resolve_left ha) hc

theorem AB.outside (h : AB D M u v) : u ∉ M ∧ v ∉ M := by
  constructor
  · intro hu
    exact h.indep.transcendental 0 (isAlgebraic_algebraMap (A := Ω) (⟨u, hu⟩ : M))
  · intro hv
    exact h.indep.transcendental 1 (isAlgebraic_algebraMap (A := Ω) (⟨v, hv⟩ : M))

/-- The last differential-field argument of Theorem 6.1.
theta is a germ in Ω. U and V are written in terms of its derivatives,
so a real nonintegral power need not be an operation on all of Ω. -/
theorem excludeFromTower {theta : Ω} (hx : D x = 1)
    (hu : u = -(x * (-D (D theta) - 2 / x * D theta)) / D theta)
    (hv : v = -(x * D theta) / theta)
    (steps : StepLemmas (x • D) u v) (base : AB (x • D) ⊥ u v)
    (h : Tower D (IntermediateField.adjoin k {x}) T) : theta ∉ T := by
  intro ht
  have hxt : x ∈ T := h.le (mem_adjoin_simple_self k x)
  have ht' := h.closed theta ht
  have ht'' := h.closed _ ht'
  have htwo : (2 : Ω) ∈ T := by simp
  have hboth : u ∈ T ∧ v ∈ T := by
    rw [hu, hv]
    exact ⟨T.div_mem (T.neg_mem (T.mul_mem hxt
      (T.sub_mem (T.neg_mem ht'') (T.mul_mem (T.div_mem htwo hxt) ht')))) ht',
      T.div_mem (T.neg_mem (T.mul_mem hxt ht')) ht⟩
  have htop := ((h.rescale hx).propagate steps base).outside
  exact htop.1 hboth.1

end
end LaneEmden
