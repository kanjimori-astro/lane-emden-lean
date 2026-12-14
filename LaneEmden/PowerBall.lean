module

public import LaneEmden.Disc
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

namespace LaneEmden.Plane
open Filter Metric
open scoped Topology
noncomputable section

/-- Uniform control of the chosen complex power on a closed disc about 1. -/
structure PowerBall (n ρ K : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ < 1
  nonneg : 0 ≤ K
  regular : ∀ w ∈ closedBall (1:ℂ) ρ, AnalyticAt ℂ (fun z : ℂ => z ^ (n:ℂ)) w
  bound : ∀ w ∈ closedBall (1:ℂ) ρ, ‖w ^ (n:ℂ)‖ ≤ 2
  lip : ∀ u ∈ closedBall (1:ℂ) ρ, ∀ v ∈ closedBall (1:ℂ) ρ,
    dist (u ^ (n:ℂ)) (v ^ (n:ℂ)) ≤ K * dist u v

theorem powerBall_exists (n : ℝ) : ∃ ρ K, PowerBall n ρ K := by
  let p : ℂ → ℂ := fun z => z ^ (n:ℂ)
  have ha : AnalyticAt ℂ p 1 := analyticAt_id.cpow analyticAt_const
    (show (1:ℂ) ∈ Complex.slitPlane from Complex.mem_slitPlane_iff.mpr (by simp))
  let K := ‖deriv p 1‖ + 1
  have ep : ∀ᶠ z in 𝓝 (1:ℂ), ‖p z‖ < 2 :=
    ha.continuousAt.norm.eventually (gt_mem_nhds (by simp [p]))
  have ed : ∀ᶠ z in 𝓝 (1:ℂ), ‖deriv p z‖ < K :=
    ha.deriv.continuousAt.norm.eventually (gt_mem_nhds (by unfold K; linarith))
  obtain ⟨s,hs,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ha.eventually_analyticAt.and (ep.and ed))
  let ρ := min s (1/2)
  have h (w : ℂ) (hw : w ∈ closedBall (1:ℂ) ρ) :
      AnalyticAt ℂ p w ∧ ‖p w‖ < 2 ∧ ‖deriv p w‖ < K :=
    he (closedBall_subset_closedBall (min_le_left _ _) hw)
  refine ⟨ρ,K,by unfold ρ; positivity,lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    by unfold K; positivity,fun w hw => (h w hw).1,
    fun w hw => (h w hw).2.1.le,?_⟩
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (h w hw).1.differentiableAt) (fun w hw => (h w hw).2.2.le) hv hu

structure SmallRadius (ρ K r : ℝ) : Prop where
  pos : 0 < r
  image : r * (r * 2) ≤ ρ
  contraction : r * (r * K) ≤ 1/2

theorem smallRadius_exists {ρ : ℝ} (hp : 0 < ρ) (K : ℝ) :
    ∃ r, SmallRadius ρ K r := by
  have h (c b : ℝ) (hb : 0 < b) : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r*(r*c) < b := by
    have hc : ContinuousAt (fun r : ℝ => r*(r*c)) 0 := by fun_prop
    exact (hc.eventually (gt_mem_nhds (by simpa using hb))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h1,h2⟩ := (hpos.and
    ((h 2 ρ hp).and (h K (1/2) (by norm_num)))).exists
  exact ⟨r,hr,h1.le,h2.le⟩

theorem SmallRadius.shrink {ρ K r s : ℝ} (h : SmallRadius ρ K r)
    (hk : 0 ≤ K) (hs : 0 < s) (le : s ≤ r) : SmallRadius ρ K s := by
  refine ⟨hs,le_trans ?_ h.image,le_trans ?_ h.contraction⟩ <;> gcongr <;> exact h.pos.le

end
end LaneEmden.Plane
