module

public import LaneEmden.Positive
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-! Polynomials in u with polynomial coefficients in v. -/
namespace LaneEmden.Plane
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
abbrev Bivar (K : Type*) [Field K] := Polynomial (Polynomial K)

noncomputable section
def coeffs (F : Bivar K) : Coeff K := fun i j => (F.coeff i).coeff j
def axisU (F : Bivar K) := F.map (Polynomial.constantCoeff : K[X] →+* K)
def axisV (F : Bivar K) := F.coeff 0

/-- v-partial derivative, taken separately in each u-coefficient. -/
def dv (F : Bivar K) : Bivar K :=
  F.sum (fun i b => monomial i (derivative b))

omit [CharZero K] in
theorem dv_coeff (F : Bivar K) (i : ℕ) :
    (dv F).coeff i = derivative (F.coeff i) := by
  rw [dv, coeff_sum, Polynomial.sum]
  by_cases hi : i ∈ F.support
  · simp [Finsupp.single_apply, hi]
  · have h0 : F.coeff i = 0 := by simpa using hi
    simp [Finsupp.single_apply, hi, h0]

def eu (F : Bivar K) := X * derivative F
def ev (F : Bivar K) := C X * dv F

omit [CharZero K] in
theorem eu_coeff (F : Bivar K) (i j : ℕ) :
    ((eu F).coeff i).coeff j = (F.coeff i).coeff j * (i : K) := by
  cases i with
  | zero => simp [eu]
  | succ i =>
    rw [eu, coeff_X_mul, coeff_derivative]
    have h : (i : K[X]) + 1 = C ((i : K) + 1) := by simp
    rw [h, mul_comm, coeff_C_mul, Nat.cast_succ, mul_comm]

omit [CharZero K] in
theorem ev_coeff (F : Bivar K) (i j : ℕ) :
    ((ev F).coeff i).coeff j = (F.coeff i).coeff j * (j : K) := by
  rw [ev, coeff_C_mul, dv_coeff]
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

/-- (3-u-nv) · u∂u F + (u+v-1) · v∂v F. Here X is u and C X is v. -/
def fieldOp (n : K) (F : Bivar K) : Bivar K :=
  (C (C 3) - X - C (C n) * C X) * eu F + (X + C X - 1) * ev F

def cofactor (c p q : K) : Bivar K :=
  C (C c) - X * C (C p) + C X * C (C q)

omit [CharZero K] in
/-- Compute every coefficient of the polynomial identity, including both axes. -/
theorem recurrence {n c p q : K} {F : Bivar K}
    (h : fieldOp n F = cofactor c p q * F) :
    Darboux n c p q (coeffs F) := by
  have atij (i j : ℕ) := congrArg (fun P : Bivar K => (P.coeff i).coeff j) h
  constructor
  · have e := atij 0 0
    simp only [fieldOp, cofactor, sub_mul, add_mul, mul_assoc, one_mul,
      coeff_add, coeff_sub, coeff_X_mul_zero, coeff_C_mul, eu_coeff,
      ev_coeff, Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add] at e
    exact e.symm
  · intro i
    have e := atij (i+1) 0
    simp only [fieldOp, cofactor, sub_mul, add_mul, mul_assoc, one_mul,
      coeff_add, coeff_sub, coeff_X_mul_zero, coeff_X_mul, coeff_C_mul,
      eu_coeff, ev_coeff, Nat.cast_zero, Nat.cast_succ] at e
    unfold coeffs
    linear_combination e
  · intro j
    have e := atij 0 (j+1)
    simp only [coeff_zero, fieldOp, cofactor, sub_mul, add_mul, mul_assoc, one_mul,
      coeff_add, coeff_sub, coeff_X_mul_zero, coeff_X_mul, coeff_C_mul,
      eu_coeff, ev_coeff, Nat.cast_zero, Nat.cast_succ] at e
    unfold coeffs
    linear_combination e
  · intro i j
    have e := atij (i+1) (j+1)
    simp only [fieldOp, cofactor, sub_mul, add_mul, mul_assoc, one_mul,
      coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, eu_coeff, ev_coeff,
      Nat.cast_succ] at e
    unfold coeffs
    linear_combination e

omit [CharZero K] in
theorem nonconstant {F : Bivar K} (hf : ∀ d : K, F ≠ C (C d)) :
    Nonconstant (coeffs F) := by
  by_contra hn
  apply hf ((F.coeff 0).coeff 0)
  ext i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j; simp
    · rw [coeff_C_zero, coeff_C_of_ne_zero hj]
      by_contra he
      exact hn ⟨0, j, Or.inr hj, he⟩
  · rw [coeff_C_of_ne_zero hi, coeff_zero]
    by_contra he
    exact hn ⟨i, j, Or.inl hi, he⟩

/-- Lemmas 3.3, 3.4 and 3.6 for a polynomial with affine cofactor.
The last conclusion is the positivity of the u-axis degree. -/
theorem axisTheorem {n c p q : K} {F : Bivar K}
    (h : fieldOp n F = cofactor c p q * F)
    (hu : axisU F ≠ 0) (hv : axisV F ≠ 0)
    (hf : ∀ d : K, F ≠ C (C d))
    (hn : n ≠ 0) (ho : n ≠ 1) (hfive : n ≠ 5) :
    c = 0 ∧ coeffs F 0 0 ≠ 0 ∧
    p = ((axisU F).natDegree : K) ∧ q = ((axisV F).natDegree : K) ∧
    (n-2)*p = 3*q ∧ 0 < (axisU F).natDegree := by
  let i := (axisU F).natDegree
  let j := (axisV F).natDegree
  have ea (m : ℕ) : (axisU F).coeff m = coeffs F m 0 := by
    rw [axisU, coeff_map]
    rfl
  have hi : coeffs F i 0 ≠ 0 := by
    rw [← ea]
    exact leadingCoeff_ne_zero.mpr hu
  have hj : coeffs F 0 j ≠ 0 := leadingCoeff_ne_zero.mpr hv
  have hi' : coeffs F (i+1) 0 = 0 := by
    rw [← ea]
    exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  have hj' : coeffs F 0 (j+1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (p := axisV F) (Nat.lt_succ_self _)
  have hd := recurrence h
  obtain ⟨hc, h0⟩ := hd.center ⟨i, hi⟩ ⟨j, hj⟩
  subst c
  obtain ⟨hp, hq⟩ := hd.degrees hi hj hi' hj'
  have hn' := mul_ne_zero hn (sub_ne_zero.mpr ho)
  refine ⟨rfl, h0, hp, hq, sub_eq_zero.mp ((mul_eq_zero.mp
    (hd.compatibility h0)).resolve_left hn'), Nat.pos_of_ne_zero ?_⟩
  intro hz
  have hp0 : p = 0 := hp.trans (by change ((axisU F).natDegree : K) = 0; rw [hz]; simp)
  exact hfive (((hd.exception h0 (nonconstant hf) hp0).resolve_left hn).resolve_left ho)

end
end LaneEmden.Plane
