module

public import LaneEmden.Spectrum
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

/-! Bound the cofactor directly in the two polynomial variables. -/
namespace LaneEmden.Plane
open Polynomial
variable {K : Type*} [Field K]

private theorem affineShape {R : Type*} [CommRing R] {H : R[X]} (hh : H.natDegree ≤ 1) :
    H = C (H.coeff 0) + X * C (H.coeff 1) := by
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | i+2 =>
    rw [coeff_add,coeff_X_mul,coeff_C_of_ne_zero (by omega),
      coeff_C_of_ne_zero (by omega),zero_add]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem axisUDiv (F : Bivar K) : axisU F = 0 ↔ C X ∣ F := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    rw [X_dvd_iff]
    have e := congrArg (fun p : K[X] => p.coeff i) h
    simpa [axisU,constantCoeff_apply] using e
  · intro h
    ext i
    simpa [axisU,constantCoeff_apply] using X_dvd_iff.mp (h i)

theorem axisVDiv (F : Bivar K) : axisV F = 0 ↔ X ∣ F := X_dvd_iff.symm

theorem fieldRow (n : K) (F : Bivar K) (i : ℕ) :
    (fieldOp n F).coeff (i+1) =
      C 3 * (eu F).coeff (i+1) - (eu F).coeff i -
        C n * (X * (eu F).coeff (i+1)) +
      (X * derivative (F.coeff i) + X * (X * derivative (F.coeff (i+1))) -
        X * derivative (F.coeff (i+1))) := by
  simp only [fieldOp,ev,sub_mul,add_mul,mul_assoc,one_mul,coeff_add,coeff_sub,
    coeff_C_mul,coeff_X_mul,dv_coeff]

theorem euRow (F : Bivar K) (i : ℕ) : (eu F).coeff i = C (i : K) * F.coeff i := by
  ext j
  rw [eu_coeff,coeff_C_mul,mul_comm]

theorem eulerDegree (P : K[X]) : (X * derivative P).natDegree ≤ P.natDegree := by
  by_cases h : derivative P = 0
  · simp [h]
  have hp : P.natDegree ≠ 0 := fun e => h (by rw [eq_C_of_natDegree_eq_zero e,derivative_C])
  rw [natDegree_X_mul h]
  exact natDegree_derivative_lt hp

/-- No total degree machinery is needed. The highest u coefficient controls
the u-linear term, and restriction to u=0 controls the constant term. -/
theorem affineCofactor {n : K} {F H : Bivar K} (h : fieldOp n F = H*F)
    (hv : axisV F ≠ 0) : ∃ c p q, H = cofactor c p q := by
  have hf : F ≠ 0 := by intro e; simp [e,axisV] at hv
  have deg : (fieldOp n F).natDegree ≤ F.natDegree+1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    rintro (_ | i) hlt
    · omega
    rw [fieldRow,euRow,euRow,coeff_eq_zero_of_natDegree_lt (p := F) (show F.natDegree < i by omega),
      coeff_eq_zero_of_natDegree_lt (p := F) (show F.natDegree < i+1 by omega)]
    simp
  have hd : H.natDegree ≤ 1 := by
    by_cases he : H = 0
    · simp [he]
    rw [h,natDegree_mul he hf] at deg
    omega
  have he := affineShape hd
  have e0 := congrArg (fun f : Bivar K => f.coeff 0) h
  rw [show (H*F).coeff 0 = H.coeff 0 * F.coeff 0 from map_mul constantCoeff H F] at e0
  simp only [fieldOp,ev,sub_mul,add_mul,mul_assoc,one_mul,coeff_add,coeff_sub,
    coeff_X_mul_zero,coeff_C_mul,dv_coeff,euRow,Nat.cast_zero,map_zero,
    mul_zero,zero_mul,zero_add,sub_zero] at e0
  have d0 : (H.coeff 0).natDegree ≤ 1 := by
    by_cases hz : H.coeff 0 = 0
    · simp [hz]
    have z := eulerDegree (F.coeff 0)
    have m := natDegree_sub_le (X * (X * derivative (F.coeff 0))) (X * derivative (F.coeff 0))
    change F.coeff 0 ≠ 0 at hv
    rw [e0,natDegree_mul hz hv] at m
    have r := natDegree_mul_le (p := (X : K[X])) (q := X * derivative (F.coeff 0))
    rw [natDegree_X] at r
    omega
  let d := F.natDegree
  have et := congrArg (fun f : Bivar K => f.coeff (d+1)) h
  have z : F.coeff (d+1) = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  rw [fieldRow,euRow,euRow,he,add_mul,mul_assoc,coeff_add,coeff_X_mul,coeff_C_mul,
    coeff_C_mul,z] at et
  have top : X * derivative (F.coeff d) = (H.coeff 1 + C (d : K)) * F.coeff d := by
    simp only [map_zero,mul_zero,sub_zero,add_zero] at et
    linear_combination et
  have d1 : (H.coeff 1 + C (d : K)).natDegree = 0 := by
    by_cases hn : H.coeff 1 + C (d : K) = 0
    · rw [hn,natDegree_zero]
    have hn' : F.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hf
    have hle := eulerDegree (F.coeff d)
    rw [top,natDegree_mul hn hn'] at hle
    omega
  obtain ⟨x,hx⟩ := natDegree_eq_zero.mp d1
  have ec : H.coeff 1 = C (x-(d:K)) := by rw [map_sub,hx,add_sub_cancel_right]
  refine ⟨(H.coeff 0).coeff 0,-(x-(d:K)),(H.coeff 0).coeff 1,?_⟩
  calc
    H = C (H.coeff 0) + X * C (H.coeff 1) := he
    _ = cofactor _ _ _ := by
      conv_lhs => rw [affineShape d0,ec]
      simp only [cofactor,map_add,map_mul,map_neg]
      ring

end LaneEmden.Plane
