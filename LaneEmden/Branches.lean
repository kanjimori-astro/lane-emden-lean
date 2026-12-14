module

public import LaneEmden.Main

@[expose] public section

namespace LaneEmden.Plane
open Filter Metric IntermediateField
open scoped Topology
noncomputable section
variable {Ω : Type*} [Field Ω] [Algebra ℂ Ω] {D : Derivation ℂ Ω Ω}
variable {a : ℂ} {f : ℂ → ℂ} {M T : FieldOver ℂ Ω}

theorem GermExtension.exp_nonzero (E : GermExtension a D) (hf : AnalyticAt ℂ f a) :
    E.val hf.cexp ≠ 0 := by
  intro e
  exact Complex.exp_ne_zero (f a) ((E.zero hf.cexp).mp e).self_of_nhds

theorem GermExtension.exp_deriv (E : GermExtension a D) (hf : AnalyticAt ℂ f a) :
    D (E.val hf.cexp) = D (E.val hf) * E.val hf.cexp := by
  rw [E.deriv,E.deriv,← E.mul]
  apply (E.eq _ _).mpr
  filter_upwards [hf.eventually_analyticAt] with z hz
  change _root_.deriv (Complex.exp ∘ f) z = _root_.deriv f z * Complex.exp (f z)
  exact ((Complex.hasDerivAt_exp (f z)).comp z
    hz.differentiableAt.hasDerivAt).deriv.trans (mul_comm _ _)

/-- An analytic elementary chain inside a differential extension. Algebraic
generators here are allowed in the ambient field. The exponential and
logarithm rules use actual holomorphic germs and equality of germs.
The logarithm is any analytic t such that exp(t) belongs to the old field. -/
inductive BranchChain (E : GermExtension a D) : FieldOver ℂ Ω → Prop
  | start : BranchChain E (IntermediateField.adjoin ℂ {E.coord})
  | algebraic {M : FieldOver ℂ Ω} (prev : BranchChain E M)
      (t : Ω) (ht : IsAlgebraic M t) : BranchChain E (extend M t)
  | exponential {M : FieldOver ℂ Ω} (prev : BranchChain E M)
      {f : ℂ → ℂ} (hf : AnalyticAt ℂ f a) (h : E.val hf ∈ M) :
      BranchChain E (extend M (E.val hf.cexp))
  | logarithm {M : FieldOver ℂ Ω} (prev : BranchChain E M)
      {t : ℂ → ℂ} (ht : AnalyticAt ℂ t a) (h : E.val ht.cexp ∈ M) :
      BranchChain E (extend M (E.val ht))

variable {E : GermExtension a D}

theorem BranchChain.elementary (c : BranchChain E T) :
    ElementaryChain D (IntermediateField.adjoin ℂ {E.coord}) T := by
  induction c with
  | start => exact .start
  | algebraic _ t ht ih => exact .step ih t (Or.inl ht)
  | exponential _ hf h ih =>
    exact .step ih _ (Or.inr (Or.inl ⟨_,h,E.exp_nonzero hf,E.exp_deriv hf⟩))
  | logarithm _ ht h ih =>
    refine .step ih _ (Or.inr (Or.inr ⟨_,h,E.exp_nonzero ht,?_⟩))
    rw [E.exp_deriv,mul_div_cancel_right₀ _ (E.exp_nonzero ht)]

variable [CharZero Ω]

theorem BranchChain.tower (c : BranchChain E T) :
    Tower D (IntermediateField.adjoin ℂ {E.coord}) T := by
  apply c.elementary.toTower
  apply closed_adjoin
  rintro y hy
  rw [Set.mem_singleton_iff] at hy
  rw [hy,E.coord_deriv]
  exact one_mem _

theorem Central.branchIndices {n r : ℝ} (h : Central n r f) (ha : a ∈ ball (0:ℂ) r)
    (chain : BranchChain E T) (member : E.val (h.analytic a ha) ∈ T) :
    n = 0 ∨ n = 1 ∨ n = 5 :=
  h.necessaryIndices ha E chain.tower member

end
end LaneEmden.Plane
