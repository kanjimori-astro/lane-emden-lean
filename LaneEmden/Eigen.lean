module

public import LaneEmden.Fractions

@[expose] public section

namespace LaneEmden.Plane
open Polynomial
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [CharZero K]
variable {D : Derivation K Ω Ω} {n a : K} {u v w : Ω}

theorem equalPowers {i j k l : ℕ} (ho : n ≠ 1)
    (h : weight n k l - weight n i j = C (C a)) : k = i ∧ l = j := by
  have e := constant_cofactor n ((k:K)-i) ((l:K)-j) a ho (by
    intro x y
    have eq := congrArg (atPair K x y) h
    simp only [weight,map_mul,map_add,map_sub,map_one,atPair_C,atPair_X,
      aeval_C,aeval_X,show ∀ z : K, algebraMap K K z = z from fun _ => rfl] at eq
    linear_combination eq)
  exact ⟨Nat.cast_injective (R := K) (sub_eq_zero.mp e.1),
    Nat.cast_injective (R := K) (sub_eq_zero.mp e.2)⟩

theorem Orbit.eigenConstant [IsAlgClosed K] (h : Orbit D n u v)
    (hn : n ≠ 0) (ho : n ≠ 1) (hf : n ≠ 5) (hu : u ≠ 0) (hv : D v ≠ 0)
    (hw : w ∈ phaseField (⊥ : FieldOver K Ω) u v) (hd : D w = a • w) :
    w ∈ (⊥ : FieldOver K Ω) := by
  by_cases h0 : w = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨F,G,hr,hg,he⟩ := asFraction hw
  have e := h.fractionIdentity hn ho hf hu hv he (a := a) (b := 0)
    (by rw [hd,Algebra.smul_def,map_zero,add_zero])
  have gn : G ≠ 0 := fun z => hg (by rw [z,map_zero])
  have fnz : F ≠ 0 := fun z => mul_ne_zero h0 hg (by rw [← he,z,map_zero])
  have gd := denominatorInvariant hr e
  rw [map_zero,map_zero,zero_mul,add_zero] at e
  have fd : F ∣ fieldOp n F := by
    apply hr.dvd_of_dvd_mul_right
    refine ⟨fieldOp n G + C (C a)*G,?_⟩
    linear_combination e
  obtain ⟨c,i,j,hc,rfl⟩ := invariantMono hn ho hf gn gd
  obtain ⟨d,k,l,_,rfl⟩ := invariantMono hn ho hf fnz fd
  rw [monoField,monoField] at e
  have eq : weight n k l - weight n i j = C (C a) := by
    apply mul_right_cancel₀ (mul_ne_zero fnz gn)
    linear_combination e
  obtain ⟨rfl,rfl⟩ := equalPowers ho eq
  have ratio : mono d k l = C (C (d/c)) * mono c k l := by
    have hh : C (C (d/c)) * C (C c) = (C (C d) : Bivar K) := by
      rw [← map_mul,← map_mul,div_mul_cancel₀ _ hc]
    rw [mono,mono,← mul_assoc,← mul_assoc,hh]
  rw [ratio,map_mul,atPair_C,aeval_C] at he
  rw [← mul_right_cancel₀ hg he]
  exact IntermediateField.algebraMap_mem _ _

end LaneEmden.Plane
