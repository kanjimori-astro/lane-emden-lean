module

public import LaneEmden.Tower
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

namespace LaneEmden
open IntermediateField
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
variable {D : Derivation k Ω Ω} {M : FieldOver k Ω} {t u v : Ω}
noncomputable section

theorem closed_bot (D : Derivation k Ω Ω) : Closed D ⊥ := by
  intro x hx
  obtain ⟨c, rfl⟩ := mem_bot.mp hx
  rw [D.map_algebraMap]
  exact zero_mem _

theorem closed_adjoin {s : Set Ω}
    (hs : ∀ t ∈ s, D t ∈ IntermediateField.adjoin k s) :
    Closed D (IntermediateField.adjoin k s) := by
  let L := IntermediateField.adjoin k s
  intro x hx
  refine IntermediateField.adjoin_induction k
    (motive := fun y _ => D y ∈ L) hs ?_ ?_ ?_ ?_ hx
  · intro a
    rw [D.map_algebraMap]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact L.add_mem ha hb
  · intro a ha h
    rw [D.leibniz_inv, smul_eq_mul, pow_two]
    exact L.mul_mem (L.neg_mem (L.mul_mem (L.inv_mem ha) (L.inv_mem ha))) h
  · intro a b ha hb h1 h2
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact L.add_mem (L.mul_mem ha h2) (L.mul_mem hb h1)

theorem extend_eq (M : FieldOver k Ω) (t : Ω) :
    extend M t = IntermediateField.adjoin k ((M : Set Ω) ∪ {t}) := by
  rw [adjoin_union, adjoin_self]
  rfl

theorem Closed.extend_of_deriv (hc : Closed D M)
    (ht : D t ∈ extend M t) : Closed D (extend M t) := by
  rw [extend_eq]
  apply closed_adjoin
  rw [← extend_eq]
  rintro y (hy | hy)
  · exact (show M ≤ extend M t from le_sup_left) (hc y hy)
  · rw [Set.mem_singleton_iff] at hy
    exact hy.symm ▸ ht

/-- Lemma 5.9(A). Algebraic independence survives an algebraic adjunction. -/
theorem algebraic_independence {ι : Type*} {z : ι → Ω}
    (h : AlgebraicIndependent M z) (ht : IsAlgebraic M t) :
    AlgebraicIndependent (extend M t) z := by
  let L := IntermediateField.adjoin M {t}
  let _ : Algebra.IsAlgebraic M L := isAlgebraic_adjoin_simple ht.isIntegral
  have e : extend M t = L.restrictScalars k :=
    (restrictScalars_adjoin_eq_sup k M {t}).symm
  rw [e]
  exact h.extendScalars L

variable [CharZero Ω]

/-- Lemma 5.7, including stability of the whole simple algebraic extension.
Restrict D to M and use uniqueness of the extension in characteristic zero. -/
theorem Closed.extend_algebraic (hc : Closed D M) (ht : IsAlgebraic M t) :
    Closed D (extend M t) := by
  let d : M →ₗ[k] M :=
    (D.toLinearMap.comp M.val.toLinearMap).codRestrict M.toSubalgebra.toSubmodule
      (fun z => hc z z.property)
  let δ : Derivation k M M := Derivation.mk' d (by
    intro x y
    apply Subtype.ext
    exact D.leibniz (x : Ω) y)
  let _ : Differential M := ⟨δ.restrictScalars ℤ⟩
  let _ : Differential Ω := ⟨D.restrictScalars ℤ⟩
  let _ : DifferentialAlgebra M Ω := ⟨fun _ => rfl⟩
  let L := IntermediateField.adjoin M {t}
  let _ : FiniteDimensional M L := IntermediateField.adjoin.finiteDimensional ht.isIntegral
  have e : extend M t = L.restrictScalars k :=
    (restrictScalars_adjoin_eq_sup k M {t}).symm
  rw [e]
  intro x hx
  let z : L := ⟨x, hx⟩
  have eq : D x = ((Differential.deriv z : L) : Ω) :=
    DifferentialAlgebra.deriv_algebraMap z
  rw [eq]
  exact (Differential.deriv z : L).property

/-- All three allowed types of adjunction give a differential field. -/
theorem Closed.step (hc : Closed D M) (ht : Allowed D M t) : Closed D (extend M t) := by
  rcases ht with h | h | ⟨hne, h⟩
  · exact hc.extend_algebraic h
  · exact hc.extend_of_deriv ((show M ≤ extend M t from le_sup_left) h)
  · apply hc.extend_of_deriv
    have h₁ : D t / t ∈ extend M t := (show M ≤ extend M t from le_sup_left) h
    have h₂ : t ∈ extend M t :=
      (show IntermediateField.adjoin k {t} ≤ extend M t from le_sup_right)
        (mem_adjoin_simple_self k t)
    simpa only [div_mul_cancel₀ _ hne] using (extend M t).mul_mem h₁ h₂

/-- Differential identities obeyed by an elementary adjunction.
The analytic facts about branches are separate from this implication. -/
def ElementaryStep (D : Derivation k Ω Ω) (M : FieldOver k Ω) (t : Ω) : Prop :=
  IsAlgebraic M t ∨
  (∃ g ∈ M, t ≠ 0 ∧ D t = D g * t) ∨
  (∃ g ∈ M, g ≠ 0 ∧ D t = D g / g)

omit [CharZero Ω] in
theorem ElementaryStep.allowed (hc : Closed D M) (hs : ElementaryStep D M t) :
    Allowed D M t := by
  rcases hs with h | ⟨g, hg, ht, h⟩ | ⟨g, hg, _, h⟩
  · exact Or.inl h
  · refine Or.inr (Or.inr ⟨ht, ?_⟩)
    rw [h, mul_div_cancel_right₀ _ ht]
    exact hc g hg
  · refine Or.inr (Or.inl ?_)
    rw [h]
    exact M.div_mem (hc g hg) hg

inductive ElementaryChain (D : Derivation k Ω Ω) (B : FieldOver k Ω) :
    FieldOver k Ω → Prop
  | start : ElementaryChain D B B
  | step {M : FieldOver k Ω} (prev : ElementaryChain D B M) (t : Ω)
      (h : ElementaryStep D M t) : ElementaryChain D B (extend M t)

/-- Differential-algebraic part of 1.46. Closure at each step is proved. -/
theorem ElementaryChain.toTower {B T : FieldOver k Ω} (h : ElementaryChain D B T)
    (hb : Closed D B) : Tower D B T := by
  induction h with
  | start => exact Tower.start hb
  | step _ t hs ih =>
    have ha := hs.allowed ih.closed
    exact Tower.step ih t ha (ih.closed.step ha)

end
end LaneEmden
