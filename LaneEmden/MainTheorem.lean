module

public import LaneEmden.Taylor

@[expose] public section

namespace LaneEmden.Plane
open Metric Filter Asymptotics
open scoped Topology
noncomputable section

/-- The intrinsic solution germ at 0 is elementary at the exceptional
indices. If it is Liouvillian at 0, the general obstruction applies. -/
theorem thetaClassification (n : ℝ) :
    (ElementaryGerm (theta n) ↔ LiouvillianGerm (theta n)) ∧
    (LiouvillianGerm (theta n) ↔ n = 0 ∨ n = 1 ∨ n = 5) := by
  obtain ⟨r,f,h,eq⟩ := theta_spec n
  have e : LiouvillianGerm (theta n) → n = 0 ∨ n = 1 ∨ n = 5 := by
    intro hl
    rw [← eq] at hl
    exact LiouvillianSolution.indices (f := f) ⟨r,h,0,mem_ball_self h.pos,hl⟩
  have s : n = 0 ∨ n = 1 ∨ n = 5 → ElementaryGerm (theta n) := by
    intro hi
    rw [← eq]
    exact h.sufficientOrigin hi
  exact ⟨⟨ElementaryGerm.liouvillian,fun l => s (e l)⟩,⟨e,fun i => (s i).liouvillian⟩⟩

theorem thetaElementaryIff (n : ℝ) :
    ElementaryGerm (theta n) ↔ n = 0 ∨ n = 1 ∨ n = 5 :=
  (thetaClassification n).1.trans (thetaClassification n).2

/-- An arbitrary regular comparison point in the manuscript and
comparison at the center give the same answer for this solution. -/
theorem thetaComparison (n : ℝ) :
    ((∃ f, ElementarySolution n f) ↔ ElementaryGerm (theta n)) ∧
    ((∃ f, LiouvillianSolution n f) ↔ LiouvillianGerm (theta n)) :=
  ⟨(elementary_exists_iff n).trans (thetaElementaryIff n).symm,
    (liouvillian_exists_iff n).trans (thetaClassification n).2.symm⟩

/-- Existence, uniqueness, parity, real convergent expansion with remainder,
and the classification allowing comparison away from the center. -/
theorem laneEmdenComplete (n : ℝ) :
    ∃ (r : ℝ) (f : ℂ → ℂ), Central n r f ∧
      (∀ (s : ℝ) (g : ℂ → ℂ), Central n s g → Set.EqOn f g (ball (0:ℂ) (min r s))) ∧
      (∀ z ∈ ball (0:ℂ) r, f (-z) = f z) ∧
      (∀ z ∈ ball (0:ℂ) r, HasSum (fun k : ℕ => (realCoeff f k : ℂ) * z^k) (f z)) ∧
      ((fun z : ℂ => f z - (1 - z^2/6 + (n:ℂ)*z^4/120)) =O[𝓝 0] (fun z => ‖z‖^6)) ∧
      (ElementarySolution n f ↔ LiouvillianSolution n f) ∧
      (LiouvillianSolution n f ↔ n = 0 ∨ n = 1 ∨ n = 5) := by
  obtain ⟨r,f,h,hu,he⟩ := laneEmden n
  exact ⟨r,f,h,hu,fun _ hz => h.even hz,fun _ hz => h.realSeries hz,h.sixthOrder,he⟩

end
end LaneEmden.Plane
