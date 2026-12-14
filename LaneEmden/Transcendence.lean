module

public import LaneEmden.Adjunction
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The algebraicity obstruction in Lemma 5.14(A).
Treat t′ = a + b t in one calculation. The primitive and exponential
cases follow by setting b = 0 and a = 0, respectively. -/
namespace LaneEmden
open Polynomial Differential
noncomputable section

section
variable {L Ω : Type*} [Field L] [Field Ω] [Algebra L Ω]
  [Differential L] [Differential Ω] [DifferentialAlgebra L Ω]

/-- A differential recurrence for *all* coefficients, including the leading
coefficient. The relation is obtained by lowering the degree of a polynomial
vanishing at t. -/
theorem minpolyRecurrence {t : Ω} (ht : IsIntegral L t)
    {a b : L} (he : t′ = algebraMap L Ω a + algebraMap L Ω b * t) (j : ℕ) :
    let P := minpoly L t
    (P.coeff j)′ =
      ((P.natDegree : L) - j) * b * P.coeff j -
        ((j : L) + 1) * a * P.coeff (j+1) := by
  let P := minpoly L t
  let d := P.natDegree
  have hm : P.Monic := minpoly.monic ht
  have root : aeval t P = 0 := minpoly.aeval L t
  let Q := mapCoeffs P + (C a + C b * X) * derivative P - C ((d : L) * b) * P
  have hQ : aeval t Q = 0 := by
    have h := deriv_aeval_eq t P
    rw [root, map_zero, he] at h
    simp only [Q, map_sub, map_add, map_mul, aeval_C, aeval_X, root, mul_zero, sub_zero]
    rw [mul_comm (_ + _)]
    exact h.symm
  have euler (i : ℕ) : (X * derivative P).coeff i = P.coeff i * (i : L) := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
  have cq (i : ℕ) : Q.coeff i =
      (P.coeff i)′ + (a * (P.coeff (i+1) * (i+1 : L)) +
        b * (P.coeff i * (i : L))) - (d : L)*b*P.coeff i := by
    simp only [Q, add_mul, mul_assoc (C b) X, coeff_sub, coeff_add, coeff_C_mul,
      euler, coeff_derivative, coeff_mapCoeffs]
  have less : Q.degree < P.degree := by
    rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
    intro i hi
    rw [cq, coeff_eq_zero_of_natDegree_lt (show P.natDegree < i+1 by omega)]
    rcases hi.eq_or_lt with rfl | hlt
    · rw [hm.coeff_natDegree, deriv.map_one_eq_zero]
      unfold d
      ring
    · rw [coeff_eq_zero_of_natDegree_lt hlt, map_zero]
      ring
  have zero : Q = 0 := by
    by_contra hn
    exact not_dvd_of_degree_lt hn less (minpoly.dvd L t hQ)
  have eq := (cq j).symm
  rw [zero, coeff_zero] at eq
  change (P.coeff j)′ = ((d : L) - j)*b*P.coeff j - ((j : L)+1)*a*P.coeff (j+1)
  linear_combination eq
end

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
variable {D : Derivation k Ω Ω} {M L : FieldOver k Ω} {t u v : Ω}

theorem closedSpan (hc : Closed D M) {s : Set Ω}
    (h : ∀ x ∈ s, D x ∈ Submodule.span M s) :
    ∀ x ∈ Submodule.span M s, D x ∈ Submodule.span M s := by
  intro x hx
  let W := Submodule.span M s
  refine Submodule.span_induction (p := fun w _ => D w ∈ W) h ?_ ?_ ?_ hx
  · rw [map_zero]; exact W.zero_mem
  · intro x y _ _ hx hy
    rw [map_add]; exact W.add_mem hx hy
  · intro c x hx hdx
    rw [IntermediateField.smul_def, smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x]
    exact W.add_mem (W.smul_mem c hdx) (W.smul_mem (⟨_, hc c c.property⟩ : M) hx)

/-- Descent of an annihilating polynomial, via the coefficients' membership
in the smaller field. Here P need not be irreducible. -/
theorem descendPolynomial {P : L[X]} (hp : P.Monic) (hz : aeval t P = 0)
    (hc : ∀ j, (P.coeff j : Ω) ∈ M) : IsAlgebraic M t := by
  let P' := P.map (algebraMap L Ω)
  have hl : P' ∈ lifts (algebraMap M Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    unfold P'
    rw [coeff_map]
    exact ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨R, hR⟩ := hl
  change R.map (algebraMap M Ω) = P' at hR
  have hmon : R.Monic := by
    apply monic_map_iff (f := algebraMap M Ω) |>.mp
    rw [hR]
    exact hp.map _
  refine ⟨R, hmon.ne_zero, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, hR]
  rw [aeval_def, eval₂_eq_eval_map] at hz
  exact hz

/-- The key transcendence assertion of 5.14(A). The coefficient span is
finite and D-stable, hence (B) puts every coefficient back in M. -/
theorem AB.transcendence (h : AB D M u v) (hc : Closed D M)
    (ht : Transcendental M t) {a b : Ω} (ha : a ∈ M) (hb : b ∈ M)
    (he : D t = a + b*t) : Transcendental (phaseField M u v) t := by
  let L := phaseField M u v
  have hle : M ≤ L := le_sup_left
  let d : L →ₗ[k] L :=
    (D.toLinearMap.comp L.val.toLinearMap).codRestrict L.toSubalgebra.toSubmodule
      (fun z => h.closed z z.property)
  let δ : Derivation k L L := Derivation.mk' d (by
    intro x y
    apply Subtype.ext
    exact D.leibniz (x : Ω) y)
  let _ : Differential L := ⟨δ.restrictScalars ℤ⟩
  let _ : Differential Ω := ⟨D.restrictScalars ℤ⟩
  let _ : DifferentialAlgebra L Ω := ⟨fun _ => rfl⟩
  intro htL
  have hi : IsIntegral L t := htL.isIntegral
  let P := minpoly L t
  let c := fun j => (P.coeff j : Ω)
  let S := Set.range c
  let W := Submodule.span M S
  have fin : S.Finite := by
    apply Set.Finite.subset ((Set.finite_Iic P.natDegree).image c |>.insert 0)
    rintro _ ⟨i, rfl⟩
    by_cases e : i ≤ P.natDegree
    · exact Or.inr ⟨i, e, rfl⟩
    · left
      simp [c, coeff_eq_zero_of_natDegree_lt (lt_of_not_ge e)]
  have cW (i : ℕ) : c i ∈ W := Submodule.subset_span ⟨i, rfl⟩
  have sub : ∀ w ∈ W, w ∈ L := by
    intro w hw
    refine Submodule.span_induction (p := fun y _ => y ∈ L) ?_ (zero_mem L)
      (fun _ _ _ _ hx hy => L.add_mem hx hy) ?_ hw
    · rintro _ ⟨i, rfl⟩
      exact (P.coeff i).property
    · intro r x _ hx
      exact L.mul_mem (hle r.property) hx
  have stable : ∀ w ∈ W, D w ∈ W := by
    apply closedSpan hc
    rintro _ ⟨j, rfl⟩
    have eq := minpolyRecurrence hi (a := (⟨a, hle ha⟩ : L)) (b := (⟨b, hle hb⟩ : L)) he j
    have eq' : D (c j) = ((P.natDegree : Ω) - j)*b*c j -
        ((j : Ω)+1)*a*c (j+1) := by
      have hh := congrArg (fun z : L => (z : Ω)) eq
      change D (c j) = _ at hh
      simpa [P, c] using hh
    rw [eq']
    apply W.sub_mem
    · have hm := M.mul_mem (M.sub_mem (M.natCast_mem P.natDegree) (M.natCast_mem j)) hb
      exact W.smul_mem (⟨_, hm⟩ : M) (cW j)
    · have hm := M.mul_mem (M.add_mem (M.natCast_mem j) (one_mem M)) ha
      exact W.smul_mem (⟨_, hm⟩ : M) (cW (j+1))
  have back := h.stable W (Module.Finite.span_of_finite M fin) sub stable
  apply ht
  exact descendPolynomial (M := M) (L := L) (P := P)
    (minpoly.monic hi) (minpoly.aeval L t) (fun j => back _ (cW j))

theorem AB.transcendenceStep (h : AB D M u v) (hc : Closed D M)
    (ht : Transcendental M t) (hs : D t ∈ M ∨ (t ≠ 0 ∧ D t / t ∈ M)) :
    Transcendental (phaseField M u v) t := by
  rcases hs with ha | ⟨hne, hb⟩
  · exact h.transcendence hc ht ha (M.zero_mem) (by simp)
  · exact h.transcendence hc ht (M.zero_mem) hb (by rw [zero_add, div_mul_cancel₀ _ hne])

end
end LaneEmden
