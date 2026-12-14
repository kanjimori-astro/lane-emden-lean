module

public import LaneEmden.Chain

@[expose] public section

/-! Finite jets for the polynomial flow. All identities needed to order
d are polynomial identities, so no infinite sums or convergence are used. -/
namespace LaneEmden.Plane
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def jac11 (n a b : K) := 3 - 2*a - n*b
def jac22 (a b : K) := a + 2*b - 1
def charPolyAt (n a b z : K) := (z - jac11 n a b)*(z - jac22 a b) + n*a*b

def euler (l : K) (A : K[X]) := C l * (X * derivative A)

theorem eulerCoeff (l : K) (A : K[X]) (i : ℕ) :
    (euler l A).coeff i = l * (i : K) * A.coeff i := by
  cases i with
  | zero => simp [euler]
  | succ i =>
    rw [euler,coeff_C_mul,coeff_X_mul,coeff_derivative,Nat.cast_succ]
    ring

def bump (x : K) (d : ℕ) := C x * X^d

private theorem bumpTimes (x : K) {d i : ℕ} (hi : i ≤ d) (G : K[X]) :
    (bump x d * G).coeff i = if i = d then x * G.coeff 0 else 0 := by
  rw [bump,mul_assoc,coeff_C_mul]
  rcases hi.eq_or_lt with rfl | h
  · simpa using congrArg (fun z : K => x*z) (coeff_X_pow_mul G i 0)
  rw [ite_eq_right (ne_of_lt h),X_pow_dvd_iff.mp (dvd_mul_right (X^d) G) i h,mul_zero]

theorem bumpCoeff (x : K) (d i : ℕ) :
    (bump x d).coeff i = if i=d then x else 0 := coeff_C_mul_X_pow x d i

theorem arcP (n : K) (U V : K[X]) :
    arc U V (P n) = U * (C 3 - U - C n * V) := by
  simp only [P,map_mul,map_sub,arc_X,arc_C,C_comp,X_comp]

theorem arcQ (U V : K[X]) :
    arc U V Q = V * (U + V - 1) := by
  simp only [Q,map_mul,map_sub,map_add,map_one,arc_X,arc_C,X_comp]

theorem patchP (n x y : K) (U V : K[X]) {d i : ℕ} (hd : 0 < d) (hi : i ≤ d) :
    (arc (U+bump x d) (V+bump y d) (P n)).coeff i = (arc U V (P n)).coeff i +
      if i=d then jac11 n (U.coeff 0) (V.coeff 0) * x - n * U.coeff 0 * y else 0 := by
  have e : arc (U+bump x d) (V+bump y d) (P n) = arc U V (P n) +
      (bump x d * (C 3 - (U+U) - C n * V - bump x d - C n*bump y d) -
        bump y d * (C n * U)) := by rw [arcP,arcP]; ring
  rw [e,coeff_add,coeff_sub,bumpTimes _ hi,bumpTimes _ hi]
  simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_C_zero,bumpCoeff,
    ite_eq_right (ne_of_lt hd),jac11]
  split <;> ring

theorem patchQ (x y : K) (U V : K[X]) {d i : ℕ} (hd : 0 < d) (hi : i ≤ d) :
    (arc (U+bump x d) (V+bump y d) Q).coeff i = (arc U V Q).coeff i +
      if i=d then V.coeff 0*x + jac22 (U.coeff 0) (V.coeff 0) * y else 0 := by
  have e : arc (U+bump x d) (V+bump y d) Q = arc U V Q +
      (bump x d * V +
        bump y d * (U+V+V-1+bump x d+bump y d)) := by rw [arcQ,arcQ]; ring
  rw [e,coeff_add,coeff_add,bumpTimes _ hi,bumpTimes _ hi]
  simp only [coeff_sub,coeff_add,show (1 : K[X]).coeff 0 = 1 by simp,bumpCoeff,ite_eq_right (ne_of_lt hd),jac22]
  split <;> ring

structure FlowJet (n l a b : K) (d : ℕ) (U V : K[X]) : Prop where
  u0 : U.coeff 0 = a
  v0 : V.coeff 0 = b
  eqU : ∀ i < d, l * (i:K) * U.coeff i = (arc U V (P n)).coeff i
  eqV : ∀ i < d, l * (i:K) * V.coeff i = (arc U V Q).coeff i

variable {n l a b : K} {U V : K[X]} {d : ℕ}

theorem FlowJet.patch (h : FlowJet n l a b d U V) (hd : 0 < d)
    (x y : K)
    (hx : (l*(d:K) - jac11 n a b)*x + n*a*y =
      (arc U V (P n)).coeff d - l*(d:K)*U.coeff d)
    (hy : -b*x + (l*(d:K) - jac22 a b)*y =
      (arc U V Q).coeff d - l*(d:K)*V.coeff d) :
    FlowJet n l a b (d+1) (U+bump x d) (V+bump y d) := by
  constructor
  · simp only [coeff_add,bumpCoeff,ite_eq_right (ne_of_lt hd),add_zero,h.u0]
  · simp only [coeff_add,bumpCoeff,ite_eq_right (ne_of_lt hd),add_zero,h.v0]
  · intro i hi
    rw [coeff_add,bumpCoeff,patchP _ _ _ _ _ hd (by omega : i ≤ d),h.u0,h.v0]
    by_cases e : i = d
    · subst i; rw [ite_eq_left rfl,ite_eq_left rfl]; linear_combination hx
    · rw [ite_eq_right e,ite_eq_right e,add_zero,add_zero,h.eqU i (by omega)]
  · intro i hi
    rw [coeff_add,bumpCoeff,patchQ _ _ _ _ hd (by omega : i ≤ d),h.u0,h.v0]
    by_cases e : i = d
    · subst i; rw [ite_eq_left rfl,ite_eq_left rfl]; linear_combination hy
    · rw [ite_eq_right e,ite_eq_right e,add_zero,add_zero,h.eqV i (by omega)]

end
end LaneEmden.Plane
