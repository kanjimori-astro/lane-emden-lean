module

public import LaneEmden.Evaluate

@[expose] public section

namespace LaneEmden.Plane
open Polynomial
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
variable {D : Derivation K Ω Ω} {n : K} {u v : Ω}

/-- Two polynomial differential equations in the ambient field. -/
structure Orbit (D : Derivation K Ω Ω) (n : K) (u v : Ω) : Prop where
  du : D u = u * (3-u-algebraMap K Ω n*v)
  dv : D v = v * (u+v-1)

theorem Orbit.differentiate (h : Orbit D n u v) (F : Bivar K) :
    D (atPair K u v F) = atPair K u v (fieldOp n F) := by
  have hh : D (atPair K u v F) = D u * atPair K u v (derivative F) +
      D v * atPair K u v (Plane.dv F) := by
    induction F using Polynomial.induction_on with
    | C b =>
      rw [atPair_C, D.map_aeval,smul_eq_mul,derivative_C,map_zero,mul_zero,zero_add,
        dv_C,atPair_C,mul_comm]
    | add f g hf hg =>
      simp only [map_add,dv_add,hf,hg]
      ring
    | monomial i b ih =>
      rw [pow_succ,← mul_assoc]
      generalize (C b * X ^ i : Bivar K) = g at ih ⊢
      rw [map_mul,D.leibniz,ih,derivative_mul,dv_mul]
      simp only [map_add,map_mul,atPair_X,dv_X,derivative_X,map_one,map_zero,smul_eq_mul]
      ring
  rw [hh,h.du,h.dv,fieldParts]
  simp only [P,Q,map_add,map_sub,map_mul,atPair_X,atPair_C,aeval_X,aeval_C,map_one,map_ofNat]

variable [CharZero K]

theorem transcendentOfDerivative (hv : D v ≠ 0) : Transcendental K v := by
  intro ha
  have ht := ha.isIntegral
  have hn := (minpoly.natDegree_pos ht).ne'
  have h := D.map_aeval (minpoly K v) v
  rw [minpoly.aeval,map_zero,smul_eq_mul] at h
  have hd := (mul_eq_zero.mp h.symm).resolve_right hv
  exact hn (derivative_eq_zero.mp
    (eq_zero_of_dvd_of_natDegree_lt (minpoly.dvd K v hd) (natDegree_derivative_lt hn)))

variable [IsAlgClosed K]

theorem Orbit.injective (h : Orbit D n u v) (hn : n ≠ 0) (ho : n ≠ 1) (hf : n ≠ 5)
    (hu : u ≠ 0) (hv : D v ≠ 0) : Function.Injective (atPair K u v) := by
  have ht := transcendentOfDerivative hv
  have cne (d : K[X]) (hd : d ≠ 0) : atPair K u v (C d) ≠ 0 := by
    rw [atPair_C]
    exact fun e => hd (transcendental_iff_injective.mp ht (by rw [e,map_zero]))
  have irr (F : Bivar K) (hi : Irreducible F) : atPair K u v F ≠ 0 := by
    intro eq
    have hd : F.natDegree ≠ 0 := by
      intro z
      obtain ⟨d,rfl⟩ := natDegree_eq_zero.mp z
      exact cne d (fun e => hi.ne_zero (by rw [e,map_zero])) eq
    have hdv : F ∣ fieldOp n F := by
      by_contra he
      obtain ⟨A,B,d,hne,e⟩ := eliminateU hi hd he
      have hh := h.differentiate F
      rw [eq,map_zero] at hh
      apply cne d hne
      rw [← e,map_add,map_mul,map_mul,eq,← hh,mul_zero,mul_zero,add_zero]
    rcases classification hn ho hf hi hdv with hx | hy
    · exact ((Associated.map (atPair K u v) hx).ne_zero_iff.mp
        (by rw [atPair_X]; exact hu)) eq
    · exact ((Associated.map (atPair K u v) hy).ne_zero_iff.mp
        (cne X X_ne_zero)) eq
  have nz (F : Bivar K) : F ≠ 0 → atPair K u v F ≠ 0 := by
    induction F using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun h0 => False.elim (h0 rfl)
    | unit f hu => exact fun _ => (hu.map (atPair K u v)).ne_zero
    | mul f g hf' hg ih =>
      intro _
      rw [map_mul]
      exact mul_ne_zero (irr g hg) (ih hf')
  intro F G e
  by_contra he
  exact nz _ (sub_ne_zero.mpr he) (by rw [map_sub,e,sub_self])

/-- Lemma 4.4 in a differential field. The two nondegeneracy tests used
on the central solution are u ≠ 0 and D v ≠ 0. -/
theorem Orbit.independent (h : Orbit D n u v) (hn : n ≠ 0) (ho : n ≠ 1) (hf : n ≠ 5)
    (hu : u ≠ 0) (hv : D v ≠ 0) : AlgebraicIndependent K ![u,v] :=
  (pair_independent_iff u v).mpr (h.injective hn ho hf hu hv)

end LaneEmden.Plane
