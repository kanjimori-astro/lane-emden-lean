module

public import LaneEmden.Finish

@[expose] public section

namespace LaneEmden.Plane
open IntermediateField
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
variable {D : Derivation K Ω Ω} {n : K} {x f z : Ω} {T : FieldOver K Ω}

/-- Differential identities for the profile f and its chosen power z.
The radial equation is multiplied by x to include the origin. -/
structure RadialData (D : Derivation K Ω Ω) (n : K) (x f z : Ω) : Prop where
  dx : D x = 1
  nz : f ≠ 0
  power : z ≠ 0
  ode : x * D (D f) + 2 * D f + x * z = 0
  chain : f * D z = algebraMap K Ω n * z * D f

theorem RadialData.x_ne (h : RadialData D n x f z) : x ≠ 0 := by
  intro e
  exact zero_ne_one ((by rw [e,map_zero] : D x = 0).symm.trans h.dx)

theorem RadialData.deriv_ne (h : RadialData D n x f z) : D f ≠ 0 := by
  intro e
  have o := h.ode
  rw [e,map_zero,mul_zero,mul_zero,zero_add,zero_add] at o
  exact mul_ne_zero h.x_ne h.power o

theorem RadialData.phase (h : RadialData D n x f z) :
    Orbit (x • D) n (-(x*z)/D f) (-(x*D f)/f) := by
  have hy := h.deriv_ne
  have hf := h.nz
  have hx := h.x_ne
  have ddy : D (D f) = -(2*D f+x*z)/x := by
    apply (eq_div_iff hx).mpr
    linear_combination h.ode
  have dz : D z = algebraMap K Ω n * z * D f / f := by
    rw [eq_div_iff hf,mul_comm,h.chain]
  constructor
  · rw [smul_apply,D.leibniz_div,map_neg,D.leibniz,h.dx,ddy,dz]
    simp only [smul_eq_mul]
    field_simp
    ring
  · rw [smul_apply,D.leibniz_div,map_neg,D.leibniz,h.dx,ddy]
    simp only [smul_eq_mul]
    field_simp
    ring

/-- A stationary logarithmic slope would force a first-order identity
which fails at a regular center with f(0) = 1. -/
theorem RadialData.moving (h : RadialData D n x f z)
    (center : (algebraMap K Ω n - 1) * x * D f + 2 * f ≠ 0) :
    (x • D) (-(x*D f)/f) ≠ 0 := by
  let u := -(x*z)/D f
  let v := -(x*D f)/f
  let E := x • D
  have hu : u ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h.x_ne h.power)) h.deriv_ne
  have hv : v ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h.x_ne h.deriv_ne)) h.nz
  have orbit : Orbit E n u v := h.phase
  intro he
  have ev : E v = 0 := he
  have s := (mul_eq_zero.mp (orbit.dv.symm.trans ev)).resolve_left hv
  have eu : E u = 0 := by rw [show u = 1-v by linear_combination s,map_sub,ev,E.map_one_eq_zero,sub_zero]
  have t := (mul_eq_zero.mp (orbit.du.symm.trans eu)).resolve_left hu
  have q : (algebraMap K Ω n - 1) * v = 2 := by linear_combination -s - t
  have vf : v*f = -(x*D f) := div_mul_cancel₀ _ h.nz
  apply center
  linear_combination -f*q + (algebraMap K Ω n - 1)*vf

variable [CharZero K] [IsAlgClosed K] [CharZero Ω]

theorem RadialData.necessaryIndices (h : RadialData D n x f z)
    (center : (algebraMap K Ω n - 1) * x * D f + 2 * f ≠ 0)
    (tower : Tower D (IntermediateField.adjoin K {x}) T) (ht : f ∈ T) :
    n = 0 ∨ n = 1 ∨ n = 5 :=
  h.phase.necessaryIndices h.dx rfl
    (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h.x_ne h.power)) h.deriv_ne)
    (h.moving center) tower ht

end LaneEmden.Plane
