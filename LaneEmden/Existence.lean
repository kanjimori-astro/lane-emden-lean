module

public import LaneEmden.Picard

@[expose] public section

namespace LaneEmden.Plane
open Filter Metric
open scoped Topology
noncomputable section
variable {n r s t ρ : ℝ} {f g : ℂ → ℂ}

/-- The fixed point solves the singular initial value problem. At the
origin the regularized equation itself gives the missing derivative. -/
theorem central_exists (n : ℝ) : ∃ (r : ℝ) (f : ℂ → ℂ), Central n r f := by
  obtain ⟨ρ,K,hp⟩ := powerBall_exists n
  obtain ⟨r,hr⟩ := smallRadius_exists hp.pos K
  obtain ⟨f,hf,hi⟩ := radialFixedPoint hp hr
  refine ⟨r,f,hr.pos,hf.analytic,hi.value,?_,?_,?_⟩
  · have e := hi.equation (mem_ball_self hr.pos)
    rw [zero_mul,zero_add,zero_mul,neg_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · exact fun z hz => mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp (hf.image z hz)) hp.small)
  · intro z hz h0
    have e := hi.equation hz
    unfold profilePower at e
    field_simp
    linear_combination e

theorem Central.integral (h : Central n r f) (ht : t ≤ r) :
    RadialIntegral t (profilePower n f) f := by
  have sub : ball (0:ℂ) t ⊆ ball (0:ℂ) r := ball_subset_ball ht
  refine ⟨h.analytic.mono sub,h.value,?_⟩
  intro z hz
  have e : z * deriv (deriv f) z + 2 * deriv f z = -(z * profilePower n f z) := by
    unfold profilePower
    linear_combination h.cleared (sub hz)
  rw [← e]
  exact radialSecond (h.analytic z (sub hz))

theorem Central.near (h : Central n r f) (hρ : 0 < ρ) :
    ∀ᶠ z in 𝓝 (0:ℂ), f z ∈ closedBall (1:ℂ) ρ := by
  have hc := (h.analytic 0 (mem_ball_self h.pos)).continuousAt
  exact hc.eventually (by rw [h.value]; exact closedBall_mem_nhds _ hρ)

/-- Uniqueness as a germ, with no restriction relating the two input radii. -/
theorem Central.uniqueGerm (h : Central n r f) (k : Central n s g) :
    f =ᶠ[𝓝 0] g := by
  obtain ⟨ρ,K,hp⟩ := powerBall_exists n
  obtain ⟨R,hR⟩ := smallRadius_exists hp.pos K
  obtain ⟨d,hd,hb⟩ := Metric.eventually_nhds_iff.mp ((h.near hp.pos).and (k.near hp.pos))
  let t := min (min r s) (min R d)
  have ht : 0 < t := lt_min (lt_min h.pos k.pos) (lt_min hR.pos hd)
  have tr : t ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have ts : t ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have tR : t ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have td : t ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have hf : Admissible ρ t f :=
    ⟨(h.integral tr).analytic,fun _ hz => (hb (lt_of_lt_of_le (mem_ball.mp hz) td)).1⟩
  have hg : Admissible ρ t g :=
    ⟨(k.integral ts).analytic,fun _ hz => (hb (lt_of_lt_of_le (mem_ball.mp hz) td)).2⟩
  have eq := uniqueIteration (hf.diameter hg hp.small)
    (hf.half hg hp (hR.shrink hp.nonneg ht tR) (h.integral tr) (k.integral ts))
  filter_upwards [ball_mem_nhds (0:ℂ) ht] with z hz
  exact eq hz

/-- The representatives even agree on the entire common disc. -/
theorem Central.uniqueOn (h : Central n r f) (k : Central n s g) :
    Set.EqOn f g (ball (0:ℂ) (min r s)) :=
  (h.analytic.mono (ball_subset_ball (min_le_left r s))).eqOn_of_preconnected_of_eventuallyEq
    (k.analytic.mono (ball_subset_ball (min_le_right r s))) (convex_ball _ _).isPreconnected
    (mem_ball_self (lt_min h.pos k.pos)) (h.uniqueGerm k)

end
end LaneEmden.Plane
