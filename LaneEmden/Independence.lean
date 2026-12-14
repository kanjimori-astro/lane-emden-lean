module

public import LaneEmden.Transcendence
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace LaneEmden
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- Reorder a transcendental extension. If (x_i) is independent over k
and t is transcendental over k(x_i), then (x_i) is independent over k(t). -/
theorem reorder {ι : Type*} {x : ι → Ω} {t : Ω}
    (hx : AlgebraicIndependent k x)
    (ht : Transcendental (IntermediateField.adjoin k (Set.range x)) t) :
    AlgebraicIndependent (IntermediateField.adjoin k {t}) x := by
  have ht' : Transcendental (Algebra.adjoin k (Set.range x)) t := by
    intro h
    exact ht (h.extendScalars (Subalgebra.inclusion_injective
      (IntermediateField.algebra_adjoin_le_adjoin k (Set.range x))))
  let y := fun o : Option ι => o.elim t x
  have hy : AlgebraicIndependent k y := (hx.option_iff_transcendental t).mpr ht'
  have hd : Disjoint ({none} : Set (Option ι)) (Set.range (some : ι → Option ι)) := by
    simp
  let f : ι → Set.range (some : ι → Option ι) := fun i => ⟨some i, i, rfl⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Option.some.inj (congrArg Subtype.val h)
  have h := (hy.adjoin_of_disjoint hd).comp f hf
  have hi : y '' ({none} : Set (Option ι)) = {t} := by simp [y]
  rw [hi] at h
  have hp : AlgebraicIndependent (Algebra.adjoin k {t}) x := h
  exact hp.extendScalars (IntermediateField.adjoin k {t})

variable {D : Derivation k Ω Ω} {M : FieldOver k Ω} {t u v : Ω}

/-- Lemma 5.14(A), from the literal AB conditions of Definition 5.3. -/
theorem AB.independentAfterTrans (h : AB D M u v) (hc : Closed D M)
    (ht : Transcendental M t) (hs : D t ∈ M ∨ (t ≠ 0 ∧ D t / t ∈ M)) :
    AlgebraicIndependent (extend M t) ![u, v] := by
  have htr := h.transcendenceStep hc ht hs
  have ran : Set.range ![u, v] = ({u, v} : Set Ω) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (hz | hz)
      · exact ⟨0, hz.symm⟩
      · exact ⟨1, (Set.mem_singleton_iff.mp hz).symm⟩
  have e : phaseField M u v =
      (IntermediateField.adjoin M (Set.range ![u, v])).restrictScalars k := by
    rw [ran, restrictScalars_adjoin_eq_sup]; rfl
  rw [e] at htr
  have ex : extend M t = (IntermediateField.adjoin M {t}).restrictScalars k :=
    (restrictScalars_adjoin_eq_sup k M {t}).symm
  rw [ex]
  exact reorder h.indep htr

end LaneEmden
