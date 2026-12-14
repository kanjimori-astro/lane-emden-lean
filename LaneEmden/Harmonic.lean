module

public import LaneEmden.Values

@[expose] public section

namespace LaneEmden.Plane
open IntermediateField
noncomputable section
variable {w : Origin}

abbrev originBase := IntermediateField.adjoin ℂ ({radiusVar} : Set Origin)

theorem radiusMember : radiusVar ∈ originBase := mem_adjoin_simple_self _ _

/-- For n=1, y=xw satisfies y''=-y. For each c with c²=-1,
(y'+cy) exp(-cx) has derivative zero and value 1 at the origin. -/
theorem harmonicExp (hw : CenterValue w 1) (hy : CenterValue (delta w) 0)
    (he : radiusVar * delta (delta w) + 2 * delta w + radiusVar * w^1 = 0)
    (c : ℂ) (hc : c^2 = -1) :
    ∃ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0), originMap.val hf ∈ originBase ∧
      w + radiusVar * delta w + algebraMap ℂ Origin c * (radiusVar * w) =
        originMap.val hf.cexp := by
  let C := algebraMap ℂ Origin c
  let x := radiusVar
  have dx : delta x = 1 := radiusDiff
  have dc : delta C = 0 := delta.map_algebraMap c
  have sq : C^2 = -1 := by unfold C; rw [← map_pow,hc,map_neg,map_one]
  have hf : AnalyticAt ℂ (fun z => c*z) 0 := analyticAt_const.mul analyticAt_id
  have eq : originMap.val hf = C*x := by
    exact (originMap.mul (analyticAt_const (v := c)) analyticAt_id).trans
      (congrArg (· * radiusVar) (originMap.constant c))
  have dv : delta (originMap.val hf.cexp) = C * originMap.val hf.cexp := by
    rw [originMap.exp_deriv hf,eq,delta.leibniz,dc,dx,smul_eq_mul,smul_eq_mul,mul_one,mul_zero,add_zero]
  have hv : CenterValue (originMap.val hf.cexp) 1 := ⟨_,hf.cexp,rfl,by simp⟩
  have hv0 := originMap.exp_nonzero hf
  refine ⟨_,hf,eq.symm ▸ originBase.mul_mem (originBase.algebraMap_mem c) radiusMember,?_⟩
  have h1 := ((hw.add (radiusValue.mul hy)).add
    ((CenterValue.const c).mul (radiusValue.mul hw)))
  have e : delta (w + x * delta w + C * (x*w)) = C * (w + x * delta w + C * (x*w)) := by
    change x * delta (delta w) + 2 * delta w + x * w^1 = 0 at he
    simp only [map_add,delta.leibniz,dx,dc,smul_eq_mul]
    linear_combination he - x*w*sq
  have v := (h1.div hv one_ne_zero).identify (by
    rw [delta.leibniz_div,smul_eq_mul]
    apply mul_eq_zero_of_right
    rw [e,dv,smul_eq_mul,smul_eq_mul]
    ring)
  norm_num at v
  exact (div_eq_iff hv0).mp v |>.trans (one_mul _)

theorem oneElementary (hw : CenterValue w 1) (hy : CenterValue (delta w) 0)
    (he : radiusVar * delta (delta w) + 2 * delta w + radiusVar * w^1 = 0) :
    ElementaryGerm w := by
  obtain ⟨f,hf,mf,ef⟩ := harmonicExp hw hy he Complex.I Complex.I_sq
  obtain ⟨g,hg,mg,eg⟩ := harmonicExp hw hy he (-Complex.I) (by rw [neg_sq,Complex.I_sq])
  let L := extend originBase (originMap.val hf.cexp)
  let T := extend L (originMap.val hg.cexp)
  have b : originBase ≤ L := le_sup_left
  have l : L ≤ T := le_sup_left
  have c : BranchChain originMap L := .exponential .start hf mf
  refine ⟨T,.exponential c hg (b mg),?_⟩
  have a : originMap.val hf.cexp ∈ T :=
    l ((show IntermediateField.adjoin ℂ {originMap.val hf.cexp} ≤ L from le_sup_right)
      (mem_adjoin_simple_self _ _))
  have d : originMap.val hg.cexp ∈ T :=
    (show IntermediateField.adjoin ℂ {originMap.val hg.cexp} ≤ T from le_sup_right)
      (mem_adjoin_simple_self _ _)
  let I := algebraMap ℂ Origin Complex.I
  have i0 : I ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ Origin).injective).mpr Complex.I_ne_zero
  have eq : w = (originMap.val hf.cexp - originMap.val hg.cexp) / (2*I*radiusVar) := by
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) i0) radiusNe)).mpr
    rw [← ef,← eg,map_neg]
    unfold I
    ring
  rw [eq]
  exact T.div_mem (T.sub_mem a d)
    (T.mul_mem (T.mul_mem (by norm_num) (T.algebraMap_mem _)) (l (b radiusMember)))

end
end LaneEmden.Plane
