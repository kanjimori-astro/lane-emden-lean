module

public import LaneEmden.Equivalence
public import LaneEmden.Existence

@[expose] public section

namespace LaneEmden.Plane
open Filter Metric
open scoped Topology
noncomputable section

/-- A central germ is represented by a solution on some positive disc. -/
def IsCentralGerm (n : ℝ) (z : MerGerm 0) : Prop :=
  ∃ (r : ℝ) (f : ℂ → ℂ) (h : Central n r f), mer (h.analytic 0 (mem_ball_self h.pos)) = z

theorem centralGerm_unique (n : ℝ) : ∃! z, IsCentralGerm n z := by
  obtain ⟨r,f,h⟩ := central_exists n
  refine ⟨_,⟨r,f,h,rfl⟩,?_⟩
  rintro _ ⟨s,g,k,rfl⟩
  exact (merEq _ _).mpr (k.uniqueGerm h)

/-- The normalized solution, independent of any choice of radius. -/
def theta (n : ℝ) : MerGerm 0 := Classical.choose (centralGerm_unique n).exists

theorem theta_spec (n : ℝ) : IsCentralGerm n (theta n) :=
  Classical.choose_spec (centralGerm_unique n).exists

theorem Central.germ_eq_theta {n r : ℝ} {f : ℂ → ℂ} (h : Central n r f) :
    mer (h.analytic 0 (mem_ball_self h.pos)) = theta n :=
  (centralGerm_unique n).unique ⟨r,f,h,rfl⟩ (theta_spec n)

/-- The existential formulation allows the elementary representation
at *any* point, not necessarily where the normalization is imposed. -/
theorem elementary_exists_iff (n : ℝ) :
    (∃ f, ElementarySolution n f) ↔ n = 0 ∨ n = 1 ∨ n = 5 := by
  constructor
  · rintro ⟨f,h⟩
    exact h.indices
  · obtain ⟨r,f,h⟩ := central_exists n
    exact fun i => ⟨f,h.sufficient i⟩

theorem liouvillian_exists_iff (n : ℝ) :
    (∃ f, LiouvillianSolution n f) ↔ n = 0 ∨ n = 1 ∨ n = 5 := by
  constructor
  · rintro ⟨f,h⟩
    exact h.indices
  · obtain ⟨r,f,h⟩ := central_exists n
    exact fun i => ⟨f,(h.sufficient i).liouvillian⟩

/-- The full classification with existence and uniqueness. The only
input is a real index. All comparisons are made on the common disc. -/
theorem laneEmden (n : ℝ) :
    ∃ (r : ℝ) (f : ℂ → ℂ), Central n r f ∧
      (∀ (s : ℝ) (g : ℂ → ℂ), Central n s g → Set.EqOn f g (ball (0:ℂ) (min r s))) ∧
      (ElementarySolution n f ↔ LiouvillianSolution n f) ∧
      (LiouvillianSolution n f ↔ n = 0 ∨ n = 1 ∨ n = 5) := by
  obtain ⟨r,f,h⟩ := central_exists n
  exact ⟨r,f,h,fun _ _ k => h.uniqueOn k,h.equivalence⟩

end
end LaneEmden.Plane
