module

public import LaneEmden.Harmonic
public import LaneEmden.Special

@[expose] public section

namespace LaneEmden.Plane
open Metric IntermediateField
noncomputable section
variable {n r : ℝ} {f : ℂ → ℂ}

theorem zeroElementary {w : Origin} (hw : CenterValue w 1) (hy : CenterValue (delta w) 0)
    (e : radiusVar * delta (delta w) + 2 * delta w + radiusVar * w^0 = 0) :
    ElementaryGerm w := by
  refine ⟨originBase,.start,?_⟩
  rw [zeroFormula radiusValue radiusDiff radiusNe hw hy e]
  exact originBase.sub_mem (one_mem _) (originBase.div_mem
    (originBase.pow_mem radiusMember 2) (by norm_num))

theorem fiveElementary {w : Origin} (hw : CenterValue w 1) (hy : CenterValue (delta w) 0)
    (hn : w ≠ 0) (e : radiusVar * delta (delta w) + 2 * delta w + radiusVar * w^5 = 0) :
    ElementaryGerm w := by
  have eq := fiveFormula radiusValue radiusDiff radiusNe hw hy hn e
  have nz : (3:Origin) + radiusVar^2 ≠ 0 := by
    intro h
    rw [h,mul_zero] at eq
    norm_num at eq
  have hh : w^2 ∈ originBase := by
    rw [(eq_div_iff nz).mpr eq]
    exact originBase.div_mem (by norm_num) (originBase.add_mem
      (by norm_num) (originBase.pow_mem radiusMember 2))
  have ha : IsAlgebraic originBase (w^2) :=
    isAlgebraic_algebraMap (A := Origin) (⟨w^2,hh⟩ : originBase)
  have c : BranchChain originMap (extend originBase w) :=
    .algebraic .start w (IsAlgebraic.of_pow (by decide : 0 < 2) ha)
  exact ⟨_,c,(show IntermediateField.adjoin ℂ {w} ≤ extend originBase w from le_sup_right)
    (mem_adjoin_simple_self _ _)⟩

/-- Sufficiency is proved for the given complex solution, without
invoking a uniqueness theorem for the singular initial value problem. -/
theorem Central.sufficientOrigin (h : Central n r f) (hi : n = 0 ∨ n = 1 ∨ n = 5) :
    ElementaryGerm (mer (h.analytic 0 (mem_ball_self h.pos))) := by
  have ha : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self h.pos
  obtain ⟨hw,hy⟩ := h.values ha
  rcases hi with rfl | rfl | rfl
  · have h' : Central ((0:ℕ):ℝ) r f := by simpa using h
    exact zeroElementary hw hy (h'.natEquation ha)
  · have h' : Central ((1:ℕ):ℝ) r f := by simpa using h
    exact oneElementary hw hy (h'.natEquation ha)
  · have h' : Central ((5:ℕ):ℝ) r f := by simpa using h
    exact fiveElementary hw hy (h.radial ha originMap).nz (h'.natEquation ha)

theorem Central.sufficient (h : Central n r f) (hi : n = 0 ∨ n = 1 ∨ n = 5) :
    ElementarySolution n f :=
  ⟨r,h,0,mem_ball_self h.pos,h.sufficientOrigin hi⟩

/-- Theorem 6.1 for any given central regular solution. -/
theorem Central.equivalence (h : Central n r f) :
    (ElementarySolution n f ↔ LiouvillianSolution n f) ∧
    (LiouvillianSolution n f ↔ n = 0 ∨ n = 1 ∨ n = 5) :=
  ⟨⟨ElementarySolution.liouvillian,fun l => h.sufficient l.indices⟩,
    ⟨LiouvillianSolution.indices,fun i => (h.sufficient i).liouvillian⟩⟩

theorem Central.elementary_iff (h : Central n r f) :
    ElementarySolution n f ↔ n = 0 ∨ n = 1 ∨ n = 5 :=
  h.equivalence.1.trans h.equivalence.2

end
end LaneEmden.Plane
