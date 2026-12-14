module

public import LaneEmden.RadialIntegral
public import LaneEmden.PowerBall

@[expose] public section

namespace LaneEmden.Plane
open Filter Metric
open scoped Topology
noncomputable section

def profilePower (n : ℝ) (f : ℂ → ℂ) (z : ℂ) := f z ^ (n:ℂ)

/-- The iterate need only be holomorphic and lie in the prescribed closed disc.
The normalization is produced by integration. -/
structure Admissible (ρ r : ℝ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f (ball (0:ℂ) r)
  image : ∀ z ∈ ball (0:ℂ) r, f z ∈ closedBall (1:ℂ) ρ

variable {n ρ K r : ℝ} {f g u v : ℂ → ℂ}

theorem Admissible.diameter (hf : Admissible ρ r f) (hg : Admissible ρ r g)
    (hs : ρ < 1) : WithinBound (ball (0:ℂ) r) f g 2 := by
  intro z hz
  have e := dist_triangle_right (f z) (g z) 1
  exact e.trans (by linarith [mem_closedBall.mp (hf.image z hz),mem_closedBall.mp (hg.image z hz)])

theorem Admissible.limit (t : ℕ → Subtype (Admissible ρ r)) (f : ℂ → ℂ)
    (ht : TendstoUniformlyOn (fun i => (t i).val) f atTop (ball (0:ℂ) r)) :
    Admissible ρ r f := by
  have he : ∀ᶠ i in atTop, DifferentiableOn ℂ (t i).val (ball (0:ℂ) r) :=
    Eventually.of_forall fun i => (t i).property.analytic.differentiableOn
  exact ⟨(ht.tendstoLocallyUniformlyOn.differentiableOn he isOpen_ball).analyticOnNhd
    isOpen_ball,fun z hz => isClosed_closedBall.mem_of_tendsto (ht.tendsto_at hz)
      (Eventually.of_forall fun i => (t i).property.image z hz)⟩

theorem Admissible.step (hf : Admissible ρ r f) (hp : PowerBall n ρ K)
    (hr : SmallRadius ρ K r) :
    ∃ u : Subtype (Admissible ρ r), RadialIntegral r (profilePower n f) u.val := by
  have ha : AnalyticOnNhd ℂ (profilePower n f) (ball (0:ℂ) r) := by
    intro z hz
    exact (hp.regular _ (hf.image z hz)).comp (hf.analytic z hz)
  obtain ⟨u,hu⟩ := radialIntegral_exists hr.pos ha
  have hb : WithinBound (ball (0:ℂ) r) (profilePower n f) (fun _ => 0) 2 := by
    intro z hz
    rw [dist_zero_right]
    exact hp.bound _ (hf.image z hz)
  have e := hu.estimate hr.pos (radialIntegral_one r) (by norm_num) hb
  exact ⟨⟨u,hu.analytic,fun z hz => mem_closedBall.mpr ((e z hz).trans hr.image)⟩,hu⟩

theorem Admissible.half (hf : Admissible ρ r f) (hg : Admissible ρ r g)
    (hp : PowerBall n ρ K) (hr : SmallRadius ρ K r)
    (hu : RadialIntegral r (profilePower n f) u)
    (hv : RadialIntegral r (profilePower n g) v)
    (A : ℝ) (ha : 0 ≤ A) (hb : WithinBound (ball (0:ℂ) r) f g A) :
    WithinBound (ball (0:ℂ) r) u v (A/2) := by
  have h : WithinBound (ball (0:ℂ) r) (profilePower n f) (profilePower n g) (K*A) := by
    intro z hz
    exact (hp.lip _ (hf.image z hz) _ (hg.image z hz)).trans
      (mul_le_mul_of_nonneg_left (hb z hz) hp.nonneg)
  have e := hu.estimate hr.pos hv (mul_nonneg hp.nonneg ha) h
  intro z hz
  apply (e z hz).trans
  rw [← mul_assoc r K A,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hr.contraction ha).trans (by apply le_of_eq; ring)

theorem radialFixedPoint (hp : PowerBall n ρ K) (hr : SmallRadius ρ K r) :
    ∃ f, Admissible ρ r f ∧ RadialIntegral r (profilePower n f) f := by
  have hs (f : Subtype (Admissible ρ r)) := f.property.step hp hr
  choose T hT using hs
  let seed : Subtype (Admissible ρ r) :=
    ⟨fun _ => 1,analyticOnNhd_const,fun _ _ => mem_closedBall_self hp.pos.le⟩
  obtain ⟨f,hf⟩ := diskIteration seed T (fun f g =>
    f.property.diameter g.property hp.small) Admissible.limit
    (fun f g => f.property.half g.property hp hr (hT f) (hT g))
  refine ⟨f.val,f.property,f.property.analytic,?_,?_⟩
  · exact (hf (mem_ball_self hr.pos)).symm.trans (hT f).value
  · intro z hz
    have eq : radialProduct f.val =ᶠ[𝓝 z] radialProduct (T f).val := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact congrArg (w * ·) (hf hw).symm
    exact ((hT f).second z hz).congr_of_eventuallyEq eq.deriv

end
end LaneEmden.Plane
