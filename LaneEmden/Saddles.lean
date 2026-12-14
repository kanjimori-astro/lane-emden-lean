module

public import LaneEmden.JetObstruction

@[expose] public section

/-! Both triangular fixed points. Integer inequalities are transferred
to arbitrary coefficient fields of characteristic zero. -/
namespace LaneEmden.Plane
open Polynomial
variable {K : Type*} [Field K] [CharZero K]
variable {n : K} {p q : ℕ} {F : Bivar K}

theorem firstDirection (n : K) : Direction n 2 3 0 := by
  refine ⟨by ring, by ring, ⟨-3*n/5,?_,?_⟩,?_⟩
  · unfold jac11; ring
  · unfold jac22; ring
  intro i hi
  have e : charPolyAt n 3 0 (2*(i:K)) = (2*(i:K)+3)*(2*(i:K)-2) := by
    unfold charPolyAt jac11 jac22; ring
  rw [e]
  apply mul_ne_zero
  · exact_mod_cast (show 2*i+3 ≠ 0 by omega)
  · apply sub_ne_zero.mpr
    exact_mod_cast (show 2*i ≠ 2 by omega)

theorem firstBound (hi : Irreducible F) (hd : F.natDegree ≠ 0)
    (hf : fieldOp n F = cofactor 0 (p:K) (q:K) * F) : p ≤ 1 := by
  by_contra! hp
  apply (firstDirection n).exclude _ hi hd hf
  constructor
  · intro i he
    have h : 2*(i:K)+3*(p:K) = 0 := by linear_combination he
    have z : 2*i + 3*p = 0 := by exact_mod_cast h
    omega
  · intro i
    have e : charPolyAt n 3 0 (-(p:K)*3+q*0-2*i) =
        (3*(p:K)+2*i-3)*(3*(p:K)+2*i+2) := by
      unfold charPolyAt jac11 jac22; ring
    rw [e]
    apply mul_ne_zero
    · apply sub_ne_zero.mpr
      exact_mod_cast (show 3*p+2*i ≠ 3 by omega)
    · exact_mod_cast (show 3*p+2*i+2 ≠ 0 by omega)

theorem secondDirection (r : ℕ) (hr : 0 < r) :
    Direction (3+(r:K)) (-(r:K)) 0 1 := by
  refine ⟨by ring, by ring, ⟨-(r:K)-1,?_,?_⟩,?_⟩
  · unfold jac11; ring
  · unfold jac22; ring
  intro i hi
  have e : charPolyAt (3+(r:K)) 0 1 (-(r:K)*i) =
      r*((i:K)-1)*((r:K)*i+1) := by unfold charPolyAt jac11 jac22; ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne')
    (sub_ne_zero.mpr (by exact_mod_cast (show i ≠ 1 by omega))))
    (by exact_mod_cast (show r*i+1 ≠ 0 by omega))

theorem secondBound (hi : Irreducible F) (hd : F.natDegree ≠ 0)
    (hf : fieldOp n F = cofactor 0 1 (q:K) * F)
    (hn : n = 2 + 3*q) : q ≤ 1 := by
  by_contra! hh
  obtain ⟨r,hr,hrq⟩ : ∃ r : ℕ, 0 < r ∧ 3+r = 2+3*q :=
    ⟨3*q-1,by omega,by omega⟩
  have e : n = 3+(r:K) := by rw [hn]; exact_mod_cast hrq.symm
  rw [e] at hf
  apply (secondDirection (K := K) r hr).exclude _ hi hd hf
  constructor
  · intro i he
    have h : (q:K)+r*i = 0 := by linear_combination -he
    have z : q+r*i=0 := by exact_mod_cast h
    omega
  · intro i
    have e : charPolyAt (3+(r:K)) 0 1 (-1*0+q*1- -(r:K)*i) =
        ((q:K)+r*i+r)*((q:K)+r*i-1) := by
      unfold charPolyAt jac11 jac22; ring
    rw [e]
    apply mul_ne_zero
    · exact_mod_cast (show q+r*i+r ≠ 0 by omega)
    · apply sub_ne_zero.mpr
      exact_mod_cast (show q+r*i ≠ 1 by omega)

end LaneEmden.Plane
