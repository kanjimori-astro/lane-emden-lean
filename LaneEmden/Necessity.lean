module

public import LaneEmden.Canonical

@[expose] public section

namespace LaneEmden.Plane
open Metric IntermediateField
noncomputable section

/-- Membership in a tower inside some differential extension of the germ
field. For arbitrary ambient universes one can use Central.necessaryIndices
directly. The existential version here ranges over fields in Type. -/
def LiouvillianGerm {a : ℂ} (z : MerGerm a) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (_ : CharZero Ω)
    (D : Derivation ℂ Ω Ω) (E : GermExtension a D) (T : FieldOver ℂ Ω),
    Tower D (IntermediateField.adjoin ℂ {E.coord}) T ∧ E.incl z ∈ T

/-- The expression and the solution may be compared at any point in a
disc witnessing central regularity. Equality is equality of germs. -/
def ElementarySolution (n : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ (r : ℝ) (h : Central n r f) (a : ℂ) (ha : a ∈ ball (0:ℂ) r),
    ElementaryGerm (mer (h.analytic a ha))

def LiouvillianSolution (n : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ (r : ℝ) (h : Central n r f) (a : ℂ) (ha : a ∈ ball (0:ℂ) r),
    LiouvillianGerm (mer (h.analytic a ha))

theorem ElementaryGerm.liouvillian {a : ℂ} {z : MerGerm a} (h : ElementaryGerm z) :
    LiouvillianGerm z := by
  obtain ⟨T,c,m⟩ := h
  exact ⟨MerGerm a,inferInstance,inferInstance,inferInstance,germDerivation a,
    canonical a,T,c.tower,m⟩

variable {n : ℝ} {f : ℂ → ℂ}

/-- Theorem 6.1 (i) implies (ii). -/
theorem ElementarySolution.liouvillian (h : ElementarySolution n f) :
    LiouvillianSolution n f := by
  obtain ⟨r,h,a,ha,he⟩ := h
  exact ⟨r,h,a,ha,he.liouvillian⟩

/-- Theorem 6.1 (ii) implies (iii). -/
theorem LiouvillianSolution.indices (h : LiouvillianSolution n f) :
    n = 0 ∨ n = 1 ∨ n = 5 := by
  obtain ⟨r,h,a,ha,Ω,field,alg,ch,D,E,T,tower,m⟩ := h
  exact h.necessaryIndices ha E tower m

/-- No hypotheses about phase variables, polynomials, or towers remain. -/
theorem ElementarySolution.indices (h : ElementarySolution n f) :
    n = 0 ∨ n = 1 ∨ n = 5 := h.liouvillian.indices

theorem indexThree (f : ℂ → ℂ) : ¬ LiouvillianSolution 3 f := by
  intro h
  have e := h.indices
  norm_num at e

end
end LaneEmden.Plane
