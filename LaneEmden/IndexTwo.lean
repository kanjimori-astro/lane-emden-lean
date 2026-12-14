module

public import LaneEmden.JetObstruction
public import LaneEmden.Linear

@[expose] public section

namespace LaneEmden.Plane
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

private theorem twoFactors {r : K} (hr : r^2=17) (z : K) :
    charPolyAt 2 (-1) 2 z = (z-(3+r)/2)*(z-(3-r)/2) := by
  unfold charPolyAt jac11 jac22
  linear_combination hr / 4

theorem indexTwoDirection {r : K} (hr : r^2 = 17) :
    Direction 2 ((3+r)/2) (-1) 2 := by
  refine ⟨by ring, by ring, ⟨(r-1)/4,?_,?_⟩,?_⟩
  · unfold jac11; linear_combination hr / 8
  · unfold jac22; ring
  intro i hi
  let l := (3+r)/2
  have eq : l^2 = 3*l+2 := by unfold l; linear_combination hr / 4
  have hl : l ≠ 0 := by intro h; rw [h] at eq; norm_num at eq
  rw [twoFactors hr]
  apply mul_ne_zero
  · change l*(i:K) - l ≠ 0
    rw [← mul_sub_one]
    exact mul_ne_zero hl (sub_ne_zero.mpr (by exact_mod_cast (show i ≠ 1 by omega)))
  · intro h
    have e : ((i:K)+1)*l = 3 := by unfold l; linear_combination h
    have z : 9 = 9*((i:K)+1)+2*((i:K)+1)^2 := by
      linear_combination ((i:K)+1)^2*eq + (3*((i:K)+1) - ((i:K)+1)*l - 3)*e
    have m : 9 = 9*(i+1)+2*(i+1)^2 := by exact_mod_cast z
    omega

theorem indexTwoExclude [IsAlgClosed K] {F : Bivar K}
    (hi : Irreducible F) (hd : F.natDegree ≠ 0)
    (hf : fieldOp 2 F = cofactor 0 1 0 * F) : False := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (17:K) (by decide : 0 < 2)
  apply (indexTwoDirection hr).exclude _ hi hd hf
  constructor
  · intro i h
    apply noWeightTwo r hr i 0
    rw [Nat.cast_zero]
    linear_combination h
  · intro i
    rw [twoFactors hr]
    apply mul_ne_zero
    · intro h
      apply noWeightTwo r hr (i+1) 0
      rw [Nat.cast_succ,Nat.cast_zero]
      linear_combination -h
    · intro h
      apply noWeightTwo r hr i 1
      rw [Nat.cast_one]
      linear_combination -h

end LaneEmden.Plane
