module

public import LaneEmden.Primitive
public import LaneEmden.Eigen

@[expose] public section

namespace LaneEmden.Plane
open IntermediateField
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [CharZero K] [IsAlgClosed K]
variable {D : Derivation K Ω Ω} {n : K} {u v x θ : Ω} {T : FieldOver K Ω}

/-- Conditions (A) and (B) over the base field now follow from the two
phase equations and nondegeneracy. -/
theorem Orbit.base (h : Orbit D n u v) (hn : n ≠ 0) (ho : n ≠ 1) (hf : n ≠ 5)
    (hu : u ≠ 0) (hv : D v ≠ 0) : AB D ⊥ u v := by
  apply baseAB n h.du h.dv
  · exact (h.independent hn ho hf hu hv).extendScalars (⊥ : FieldOver K Ω)
  · exact fun _ hw => h.noPrimitive hn ho hf hu hv hw
  · exact fun _ hw _ he => h.eigenConstant hn ho hf hu hv hw he

variable [CharZero Ω]

theorem Orbit.necessaryIndices (h : Orbit (x • D) n u v) (hx : D x = 1)
    (slope : v = -(x * D θ) / θ) (hu : u ≠ 0) (hv : (x • D) v ≠ 0)
    (tower : Tower D (IntermediateField.adjoin K {x}) T) (ht : θ ∈ T) :
    n = 0 ∨ n = 1 ∨ n = 5 := by
  by_contra! hn
  exact noLiouvillianFromSlope hx slope (h.base hn.1 hn.2.1 hn.2.2 hu hv) tower ht

end LaneEmden.Plane
