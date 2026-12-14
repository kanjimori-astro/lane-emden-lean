module

public import LaneEmden.Affine

@[expose] public section

namespace LaneEmden.Plane
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

theorem dv_C (P : K[X]) : dv (C P) = C (derivative P) := by
  ext i : 2
  rw [dv_coeff]
  by_cases hi : i = 0
  · simp [hi]
  · rw [coeff_C_of_ne_zero hi,coeff_C_of_ne_zero hi,map_zero]

theorem dv_X : dv (X : Bivar K) = 0 := by
  ext i : 2
  rw [dv_coeff,coeff_X]
  split <;> simp

theorem dv_add (F G : Bivar K) : dv (F+G) = dv F + dv G := by
  ext i : 2
  simp only [dv_coeff,coeff_add,map_add]

theorem dv_sub (F G : Bivar K) : dv (F-G) = dv F - dv G := by
  ext i : 2
  simp only [dv_coeff,coeff_sub,map_sub]

theorem dv_mul (F G : Bivar K) : dv (F*G) = dv F * G + F * dv G := by
  ext i : 2
  simp only [dv_coeff,coeff_add,coeff_mul,map_sum,derivative_mul,Finset.sum_add_distrib]

theorem dv_comm (F : Bivar K) : dv (derivative F) = derivative (dv F) := by
  ext i : 2
  rw [dv_coeff,coeff_derivative,coeff_derivative,dv_coeff,derivative_mul]
  simp

def arc (U V : K[X]) : Bivar K →+* K[X] :=
  (evalRingHom U).comp (mapRingHom (compRingHom V))

theorem arc_C (U V P : K[X]) : arc U V (C P) = P.comp V := by
  simp [arc]

theorem arc_X (U V : K[X]) : arc U V X = U := by
  simp [arc]

theorem arc_chain (U V : K[X]) (F : Bivar K) :
    derivative (arc U V F) = derivative U * arc U V (derivative F) +
      derivative V * arc U V (dv F) := by
  induction F using Polynomial.induction_on with
  | C b => simp [arc_C,dv_C,derivative_comp]
  | add f g hf hg =>
    simp only [map_add,dv_add,hf,hg]
    ring
  | monomial i b ih =>
    rw [pow_succ,← mul_assoc]
    generalize (C b * X ^ i : Bivar K) = g at ih ⊢
    rw [map_mul,derivative_mul,ih,derivative_mul,dv_mul]
    simp only [map_add,map_mul,arc_X,dv_X,derivative_X,map_one,map_zero]
    ring

def P (n : K) : Bivar K := X*(C (C 3) - X - C (C n)*C X)
def Q : Bivar K := C X*(X+C X-1)

theorem fieldParts (n : K) (F : Bivar K) :
    fieldOp n F = P n * derivative F + Q * dv F := by
  unfold fieldOp P Q ev eu
  ring

/-- First variational equations for an invariant polynomial. -/
theorem gradU {n : K} {F H : Bivar K} (h : fieldOp n F = H*F) :
    fieldOp n (derivative F) =
      derivative H * F + (H - derivative (P n))*derivative F - derivative Q * dv F := by
  rw [fieldParts] at h ⊢
  have e := congrArg derivative h
  simp only [map_add,derivative_mul,← dv_comm] at e
  linear_combination e

theorem gradV {n : K} {F H : Bivar K} (h : fieldOp n F = H*F) :
    fieldOp n (dv F) =
      dv H * F + (H - dv Q)*dv F - dv (P n) * derivative F := by
  rw [fieldParts] at h ⊢
  have e := congrArg dv h
  simp only [dv_add,dv_mul,dv_comm] at e
  linear_combination e

end
end LaneEmden.Plane
