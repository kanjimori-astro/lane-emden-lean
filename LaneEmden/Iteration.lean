module

public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace LaneEmden.Plane
open Filter Metric
open scoped Topology
noncomputable section

/-- Uniform estimate only on S. Representatives may differ outside S. -/
def WithinBound (S : Set ℂ) (f g : ℂ → ℂ) (A : ℝ) : Prop :=
  ∀ z ∈ S, dist (f z) (g z) ≤ A

theorem halfLimit (B : ℝ) :
    Tendsto (fun k : ℕ => ((1:ℝ)/2)^k * B) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const B

/-- A bounded family, closed under uniform limits on S. Only the values
on S are determined by the iteration. -/
theorem diskIteration {S : Set ℂ} {G : (ℂ → ℂ) → Prop}
    (seed : Subtype G) (T : Subtype G → Subtype G)
    (diam : ∀ f g : Subtype G, WithinBound S f.val g.val 2)
    (closed : ∀ (u : ℕ → Subtype G) (f : ℂ → ℂ),
      TendstoUniformlyOn (fun i => (u i).val) f atTop S → G f)
    (half : ∀ (f g : Subtype G) (A : ℝ), 0 ≤ A → WithinBound S f.val g.val A →
      WithinBound S (T f).val (T g).val (A/2)) :
    ∃ f : Subtype G, Set.EqOn (T f).val f.val S := by
  let u : ℕ → Subtype G := fun k => T^[k] seed
  have next (k : ℕ) : u (k+1) = T (u k) := Function.iterate_succ_apply' T k seed
  have est (k i j : ℕ) : k ≤ i → k ≤ j →
      WithinBound S (u i).val (u j).val (((1:ℝ)/2)^k*2) := by
    induction k generalizing i j with
    | zero =>
      intro _ _
      simpa using diam (u i) (u j)
    | succ k ih =>
      intro hi hj
      obtain _ | i := i
      · omega
      obtain _ | j := j
      · omega
      rw [next,next,show ((1:ℝ)/2)^(k+1)*2 = ((1/2)^k*2)/2 by rw [pow_succ]; ring]
      exact half _ _ _ (by positivity) (ih i j (by omega) (by omega))
  have hc : UniformCauchySeqOn (fun i => (u i).val) atTop S := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := ((halfLimit 2).eventually (gt_mem_nhds hε)).exists
    exact ⟨k,fun i hi j hj z hz => lt_of_le_of_lt (est k i j hi hj z hz) hk⟩
  have lim (z : ℂ) : ∃ y : ℂ, z ∈ S → Tendsto (fun i => (u i).val z) atTop (𝓝 y) := by
    by_cases h : z ∈ S
    · obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq h)
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun hz => (h hz).elim⟩
  choose f hf using lim
  have conv : TendstoUniformlyOn (fun i => (u i).val) f atTop S :=
    hc.tendstoUniformlyOn_of_tendsto hf
  let F : Subtype G := ⟨f,closed u f conv⟩
  refine ⟨F,?_⟩
  intro z hz
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp conv (ε/2) (by positivity))
  have e := half F (u N) (ε/2) (by positivity) (fun t ht => (hN N le_rfl t ht).le) z hz
  rw [← next] at e
  have l : dist (F.val z) ((u (N+1)).val z) < ε/2 := hN _ (by omega) z hz
  exact (dist_triangle_right _ _ ((u (N+1)).val z)).trans (by linarith)

theorem uniqueIteration {S : Set ℂ} {f g : ℂ → ℂ}
    (diam : WithinBound S f g 2)
    (half : ∀ A : ℝ, 0 ≤ A → WithinBound S f g A → WithinBound S f g (A/2)) :
    Set.EqOn f g S := by
  have est (k : ℕ) : WithinBound S f g (((1:ℝ)/2)^k*2) := by
    induction k with
    | zero => simpa using diam
    | succ k ih =>
      rw [show ((1:ℝ)/2)^(k+1)*2 = ((1/2)^k*2)/2 by rw [pow_succ]; ring]
      exact half _ (by positivity) ih
  exact fun z hz => dist_le_zero.mp (ge_of_tendsto' (halfLimit 2) (fun k => est k z hz))

end
end LaneEmden.Plane
