module

public import LaneEmden.Plane

@[expose] public section

namespace LaneEmden.Plane
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
noncomputable section

/-- The polynomial whose coefficient recurrence models either restriction. -/
def bin (a d : K) (m : ℕ) : K[X] := C d * (1 - C a⁻¹ * X) ^ m

omit [CharZero K] in
theorem bin_ode {a : K} (ha : a ≠ 0) (d : K) (m : ℕ) :
    (C a - X) * derivative (bin a d m) = C (-(m : K)) * bin a d m := by
  have fac : C a - X = C a * (1 - C a⁻¹ * X) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  unfold bin
  cases m with
  | zero => simp
  | succ m =>
    rw [fac, derivative_C_mul, derivative_pow, Nat.add_sub_cancel,
      derivative_sub, derivative_one, derivative_C_mul_X, zero_sub, map_neg, pow_succ]
    have hc : C a * C a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    generalize (1 - C a⁻¹ * X : K[X]) = z
    linear_combination -C d * C (↑(m+1) : K) * z^m * z * hc

omit [CharZero K] in
theorem bin_rec {a : K} (ha : a ≠ 0) (d : K) (m i : ℕ) :
    a * ((i : K)+1) * (bin a d m).coeff (i+1) =
    ((i : K)-(m : K)) * (bin a d m).coeff i := by
  have h := congrArg (fun P : K[X] => P.coeff i) (bin_ode ha d m)
  simp only [sub_mul, coeff_sub, coeff_C_mul, coeff_derivative] at h
  cases i with
  | zero =>
    simp only [coeff_X_mul_zero, Nat.cast_zero] at h ⊢
    linear_combination h
  | succ i =>
    rw [coeff_X_mul, coeff_derivative] at h
    push_cast at h ⊢
    linear_combination h

/-- Solve the recurrence even when m = 0, without analytic power series. -/
theorem solveAxis {P : K[X]} {a d : K} (ha : a ≠ 0) (m : ℕ)
    (h0 : P.coeff 0 = d)
    (h : ∀ i : ℕ, a * ((i : K)+1) * P.coeff (i+1) =
                       ((i : K)-(m : K)) * P.coeff i) :
    P = bin a d m := by
  ext i
  induction i with
  | zero =>
    rw [h0]
    change d = constantCoeff (bin a d m)
    rw [bin, map_mul, map_pow, map_sub, map_one, map_mul]
    simp
  | succ i ih =>
    have hn : (i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    apply mul_left_cancel₀ (mul_ne_zero ha hn)
    rw [h i, ih, bin_rec ha]

/-- Lemma 3.3, explicit unnormalized forms of both axes. -/
theorem restrictions {n c p q : K} {F : Bivar K}
    (h : fieldOp n F = cofactor c p q * F)
    (hu : axisU F ≠ 0) (hv : axisV F ≠ 0) :
    c = 0 ∧ coeffs F 0 0 ≠ 0 ∧
    p = ((axisU F).natDegree : K) ∧ q = ((axisV F).natDegree : K) ∧
    axisU F = bin 3 (coeffs F 0 0) (axisU F).natDegree ∧
    axisV F = bin 1 (coeffs F 0 0) (axisV F).natDegree := by
  let i := (axisU F).natDegree
  let j := (axisV F).natDegree
  have ea (m : ℕ) : (axisU F).coeff m = coeffs F m 0 := by
    rw [axisU, coeff_map]
    rfl
  have eb (m : ℕ) : (axisV F).coeff m = coeffs F 0 m := rfl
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
  refine ⟨rfl, h0, hp, hq, ?_, ?_⟩
  · apply solveAxis (by norm_num : (3 : K) ≠ 0) i (ea 0)
    intro k
    rw [ea, ea, ← hp]
    simpa only [sub_zero] using hd.row k
  · apply solveAxis (one_ne_zero : (1 : K) ≠ 0) j (eb 0)
    intro k
    rw [eb, eb, ← hq]
    linear_combination -hd.col k

end
end LaneEmden.Plane
