import LaneEmden

/- Independent checks of the public interfaces. In particular none of the
examples has a lifting hypothesis. Change an interface and these will fail. -/
open LaneEmden IntermediateField
section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]
variable {D : Derivation k Ω Ω} {M T : IntermediateField k Ω} {t u v x θ : Ω}

example (h : AB D M u v) (hc : Closed D M) (ht : IsAlgebraic M t) :
    AB D (extend M t) u v :=
  h.algebraicStep hc ht

example (h : AB D M u v) (hc : Closed D M) (ht : Transcendental M t)
    (hs : D t ∈ M ∨ (t ≠ 0 ∧ D t / t ∈ M)) : AB D (extend M t) u v :=
  h.transcendentalStep hc ht hs (hc.step (Or.inr hs))

example (h : AB D M u v) (tower : Tower D M T) :
    AlgebraicIndependent T ![u,v] ∧ u ∉ T ∧ v ∉ T :=
  tower.obstruction h

example (hx : D x = 1) (hv : v = -(x * D θ) / θ)
    (base : AB (x • D) ⊥ u v) (tower : Tower D (IntermediateField.adjoin k {x}) T) :
    θ ∉ T :=
  noLiouvillianFromSlope hx hv base tower

end

#check LaneEmden.AB.algebraicStep
#check LaneEmden.AB.transcendentalStep
#check LaneEmden.Tower.preserveAB
#check LaneEmden.Tower.obstruction
#check LaneEmden.noLiouvillianFromSlope
#check LaneEmden.noElementaryChain
#check LaneEmden.exclusionFromPhaseData
#check LaneEmden.Plane.classification
#check LaneEmden.Plane.Orbit.independent
#check LaneEmden.Plane.Orbit.noPrimitive
#check LaneEmden.Plane.Orbit.eigenConstant
#check LaneEmden.Plane.Orbit.base
#check LaneEmden.Plane.RadialData.necessaryIndices
#check LaneEmden.Plane.Central.necessaryIndices
#check LaneEmden.Plane.Central.elementaryIndices

open LaneEmden.Plane
section
variable {Ω : Type*} [Field Ω] [Algebra ℂ Ω] [CharZero Ω]
variable {D : Derivation ℂ Ω Ω} {T : IntermediateField ℂ Ω}
variable {n r : ℝ} {a : ℂ} {f : ℂ → ℂ}

example (h : Central n r f) (ha : a ∈ Metric.ball (0:ℂ) r) (E : GermExtension a D)
    (tower : Tower D (IntermediateField.adjoin ℂ {E.coord}) T)
    (ht : E.val (h.analytic a ha) ∈ T) : n = 0 ∨ n = 1 ∨ n = 5 :=
  h.necessaryIndices ha E tower ht

example (h : Central 3 r f) (ha : a ∈ Metric.ball (0:ℂ) r) (E : GermExtension a D)
    (tower : Tower D (IntermediateField.adjoin ℂ {E.coord}) T) :
    E.val (h.analytic a ha) ∉ T := by
  intro ht
  have e := h.necessaryIndices ha E tower ht
  norm_num at e
end

#check LaneEmden.Plane.BranchChain.tower
#check LaneEmden.Plane.Central.elementaryGermIndices
#check LaneEmden.Plane.ElementarySolution.liouvillian
#check LaneEmden.Plane.LiouvillianSolution.indices
#check LaneEmden.Plane.ElementarySolution.indices
#check LaneEmden.Plane.indexThree
#check LaneEmden.Plane.Central.sufficient
#check LaneEmden.Plane.Central.equivalence
#check LaneEmden.Plane.Central.elementary_iff

example {n r : ℝ} {f : ℂ → ℂ} (h : Central n r f) :
    ElementarySolution n f ↔ n = 0 ∨ n = 1 ∨ n = 5 :=
  h.elementary_iff

example {r : ℝ} {f : ℂ → ℂ} (h : Central 5 r f) :
    ElementarySolution 5 f :=
  h.elementary_iff.mpr (Or.inr (Or.inr rfl))

example {f : ℂ → ℂ} : ¬ ElementarySolution (3/2) f := by
  intro h
  have e := h.indices
  norm_num at e

/- The new interfaces do not require an analytic solution as input. -/
#check LaneEmden.Plane.central_exists
#check LaneEmden.Plane.Central.uniqueGerm
#check LaneEmden.Plane.Central.uniqueOn
#check LaneEmden.Plane.centralGerm_unique
#check LaneEmden.Plane.theta_spec
#check LaneEmden.Plane.Central.realSeries
#check LaneEmden.Plane.Central.coefficientRecurrence
#check LaneEmden.Plane.Central.sixthOrder
#check LaneEmden.Plane.thetaComparison
#check LaneEmden.Plane.laneEmden
#check LaneEmden.Plane.thetaClassification
#check LaneEmden.Plane.thetaElementaryIff
#check LaneEmden.Plane.laneEmdenComplete

example (n : ℝ) : ∃! z : MerGerm 0, IsCentralGerm n z :=
  centralGerm_unique n

example (n : ℝ) :
    ElementaryGerm (theta n) ↔ n = 0 ∨ n = 1 ∨ n = 5 :=
  thetaElementaryIff n

example : ElementaryGerm (theta 0) := (thetaElementaryIff _).mpr (by norm_num)
example : ElementaryGerm (theta 1) := (thetaElementaryIff _).mpr (by norm_num)
example : ElementaryGerm (theta 5) := (thetaElementaryIff _).mpr (by norm_num)
example : ¬ LiouvillianGerm (theta 3) := by
  rw [(thetaClassification 3).2]
  norm_num
example : ¬ ElementaryGerm (theta (3/2)) := by
  rw [thetaElementaryIff]
  norm_num
example : ¬ ∃ f, LiouvillianSolution 2 f := by
  rw [liouvillian_exists_iff]
  norm_num

example (n : ℝ) : ∃ (r : ℝ) (f : ℂ → ℂ), Central n r f ∧
    (∀ (s : ℝ) (g : ℂ → ℂ), Central n s g → Set.EqOn f g (Metric.ball (0:ℂ) (min r s))) ∧
    (ElementarySolution n f ↔ LiouvillianSolution n f) ∧
    (LiouvillianSolution n f ↔ n = 0 ∨ n = 1 ∨ n = 5) :=
  laneEmden n
