module

public import LaneEmden.Saddles
public import LaneEmden.IndexTwo

@[expose] public section

namespace LaneEmden.Plane
open Polynomial
variable {K : Type*} [Field K]

theorem axesInvariant (n : K) :
    (X : Bivar K) ∣ fieldOp n X ∧ (C X : Bivar K) ∣ fieldOp n (C X) := by
  constructor
  · refine ⟨C (C 3) - X - C (C n) * C X, ?_⟩
    rw [fieldParts,dv_X,derivative_X,mul_one,mul_zero,add_zero]; rfl
  · refine ⟨X + C X - 1, ?_⟩
    rw [fieldParts,dv_C,derivative_C,derivative_X,map_one,mul_zero,mul_one,zero_add]; rfl

/-- Theorem 3.19. Over any algebraically closed field of characteristic
zero, no irreducible invariant other than the two coordinate variables
exists, up to multiplication by a unit, outside the three indices. -/
theorem classification [CharZero K] [IsAlgClosed K] {n : K} {F : Bivar K}
    (hn : n ≠ 0) (ho : n ≠ 1) (hf : n ≠ 5)
    (hi : Irreducible F) (h : F ∣ fieldOp n F) :
    Associated X F ∨ Associated (C X) F := by
  by_cases hx : X ∣ F
  · exact Or.inl (irreducible_X.associated_of_dvd hi hx)
  by_cases hy : C X ∣ F
  · exact Or.inr ((prime_C_iff.mpr prime_X).irreducible.associated_of_dvd hi hy)
  have hu : axisU F ≠ 0 := fun e => hy ((axisUDiv F).mp e)
  have hv : axisV F ≠ 0 := fun e => hx ((axisVDiv F).mp e)
  have nc : ∀ d : K, F ≠ C (C d) := by
    intro d eq
    by_cases hd : d = 0
    · exact hi.ne_zero (by simp [eq,hd])
    exact hi.not_isUnit (eq.symm ▸ isUnit_C.mpr (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd)))
  obtain ⟨H,hH⟩ := h
  rw [mul_comm] at hH
  obtain ⟨c,r,s,rfl⟩ := affineCofactor hH hv
  obtain ⟨rfl,_,rfl,rfl,compat,pos⟩ := axisTheorem hH hu hv nc hn ho hf
  let p := (axisU F).natDegree
  let q := (axisV F).natDegree
  have hd : F.natDegree ≠ 0 :=
    (lt_of_lt_of_le pos (show p ≤ F.natDegree from natDegree_map_le)).ne'
  have hp : p = 1 := Nat.le_antisymm (firstBound hi hd hH) pos
  change fieldOp n F = cofactor 0 (p:K) (q:K) * F at hH
  change (n-2)*(p:K) = 3*(q:K) at compat
  rw [hp,Nat.cast_one] at hH compat
  have he : n = 2 + 3*(q:K) := by linear_combination compat
  have hq : q ≤ 1 := secondBound hi hd hH he
  rcases Nat.eq_zero_or_pos q with hq0 | hq1
  · rw [hq0,Nat.cast_zero] at hH he
    rw [mul_zero,add_zero] at he
    rw [he] at hH
    exact False.elim (indexTwoExclude hi hd hH)
  · have hq' : q = 1 := by omega
    rw [hq'] at he
    exact False.elim (hf (by norm_num at he;exact he))

end LaneEmden.Plane
