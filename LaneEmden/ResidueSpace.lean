module

public import LaneEmden.Separation

@[expose] public section

/-! Stability and finite dimension of the space of residues. -/
namespace LaneEmden
open IntermediateField Module Polynomial Differential
noncomputable section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
variable {M L : FieldOver k Ω} {s w a : Ω} {D : Derivation k Ω Ω}

theorem RegularAt.deriv (h : RegularAt L s w a) (hl : Closed D L)
    (ds : ∃ R : L[X], aeval s R = D s ∧ atZero L R = 0) :
    RegularAt L s (D w) (D a) := by
  obtain ⟨r,hr,hr0⟩ := ds
  obtain ⟨p,q,hq,hp,he⟩ := h
  let d : L →ₗ[k] L :=
    (D.toLinearMap.comp L.val.toLinearMap).codRestrict L.toSubalgebra.toSubmodule
      (fun z => hl z z.property)
  let δ : Derivation k L L := Derivation.mk' d (by
    intro x y
    apply Subtype.ext
    exact D.leibniz (x : Ω) y)
  let _ : Differential L := ⟨δ.restrictScalars ℤ⟩
  let _ : Differential Ω := ⟨D.restrictScalars ℤ⟩
  let _ : DifferentialAlgebra L Ω := ⟨fun _ => rfl⟩
  let F := fun f : L[X] => mapCoeffs f + derivative f * r
  have ev (f : L[X]) : aeval s (F f) = D (aeval s f) := by
    simp only [F,map_add,map_mul,hr]
    exact (deriv_aeval_eq s f).symm
  have ct (f : L[X]) : atZero L (F f) = D (atZero L f) := by
    simp only [F,map_add,map_mul,hr0,mul_zero,add_zero]
    simp only [atZero,RingHom.comp_apply,constantCoeff_apply,coeff_mapCoeffs]
    rfl
  refine ⟨F p*q - p*F q,q*q,by rw [map_mul]; exact mul_ne_zero hq hq,?_,?_⟩
  · simp only [map_sub,map_mul,ev,hp,D.leibniz,smul_eq_mul]; ring
  · simp only [map_sub,map_mul,ct,he,D.leibniz,smul_eq_mul]; ring

def residues (hle : M ≤ L) (s : Ω) (W : Submodule (extend M s) Ω) : Submodule M Ω where
  carrier := {a | ∃ w ∈ W, RegularAt L s w a}
  zero_mem' := ⟨0,W.zero_mem, RegularAt.const s (zero_mem L)⟩
  add_mem' := by
    rintro a b ⟨w,hw,h⟩ ⟨y,hy,g⟩
    exact ⟨w+y,W.add_mem hw hy,h.add g⟩
  smul_mem' := by
    rintro c a ⟨w,hw,h⟩
    have cm : (c : Ω) ∈ extend M s := (show M ≤ extend M s from le_sup_left) c.property
    exact ⟨(c : Ω)*w,W.smul_mem (⟨c,cm⟩ : extend M s) hw,
      (RegularAt.const s (hle c.property)).mul h⟩

/-- A linearly independent family of constant terms lifts to a linearly
independent family in W. In particular the residue space is finite. -/
theorem residuesFinite (hle : M ≤ L) (hs : Transcendental L s)
    (hm : Transcendental M s) (W : Submodule (extend M s) Ω)
    (hw : FiniteDimensional (extend M s) W) :
    FiniteDimensional M (residues hle s W) := by
  classical
  let S := residues hle s W
  let I := Basis.ofVectorSpaceIndex M S
  let b := Basis.ofVectorSpace M S
  have lift (i : I) : ∃ y : W, RegularAt L s y (b i) := by
    obtain ⟨w,hw',e⟩ := (b i).property
    exact ⟨⟨w,hw'⟩,e⟩
  choose y hy using lift
  have hi := b.linearIndependent.map' S.subtype S.ker_subtype
  have hw' : LinearIndependent (extend M s) y :=
    LinearIndependent.of_comp W.subtype (liftResidueIndependence hle hs hm hi hy)
  let _ : Finite I := hw'.finite
  exact Module.Finite.of_basis b

theorem AB.residue_mem {u v : Ω} (h : AB D M u v)
    (hs : Transcendental (phaseField M u v) s) (hm : Transcendental M s)
    (ds : ∃ R : (phaseField M u v)[X], aeval s R = D s ∧ atZero (phaseField M u v) R = 0)
    {W : Submodule (extend M s) Ω} (hf : FiniteDimensional (extend M s) W)
    (hd : ∀ w ∈ W, D w ∈ W) (hw : w ∈ W)
    (hr : RegularAt (phaseField M u v) s w a) : a ∈ M := by
  have le : M ≤ phaseField M u v := le_sup_left
  refine h.stable _ (residuesFinite le hs hm W hf) ?_ ?_ a ⟨w,hw,hr⟩
  · rintro c ⟨x,_,hx⟩
    exact hx.mem
  · rintro c ⟨x,hx,g⟩
    exact ⟨D x,hd x hx,g.deriv h.closed ds⟩

end
end LaneEmden
