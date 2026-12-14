module

public import LaneEmden.Reduction
public import LaneEmden.Linear

@[expose] public section

/-! Interface between Chapters 4 and 5. -/
namespace LaneEmden
open IntermediateField
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
variable {D : Derivation k Ω Ω} {u v : Ω}

/-- Closure follows directly from the two polynomial phase equations. -/
theorem phaseClosed (n : k)
    (hu : D u = u * (3 - u - algebraMap k Ω n * v))
    (hv : D v = v * (u + v - 1)) :
    Closed D (phaseField ⊥ u v) := by
  let L := IntermediateField.adjoin k ({u,v} : Set Ω)
  have e : phaseField (⊥ : FieldOver k Ω) u v = L := sup_eq_right.mpr bot_le
  have hum : u ∈ L := subset_adjoin k _ (by simp)
  have hvm : v ∈ L := subset_adjoin k _ (by simp)
  rw [e]
  apply closed_adjoin
  rintro y (h | h)
  · rw [h, hu]
    exact L.mul_mem hum (L.sub_mem (L.sub_mem (by simp) hum)
      (L.mul_mem (L.algebraMap_mem n) hvm))
  · rw [Set.mem_singleton_iff] at h
    rw [h, hv]
    exact L.mul_mem hvm (L.sub_mem (L.add_mem hum hvm) L.one_mem)

/-- The input data from 2.2, 4.4 and 4.9 suffice for the initial field.
The implication of 4.11 is proved by restricting D to its image on W. -/
theorem baseAB [IsAlgClosed k] (n : k)
    (hu : D u = u * (3 - u - algebraMap k Ω n * v))
    (hv : D v = v * (u + v - 1))
    (hi : AlgebraicIndependent (⊥ : FieldOver k Ω) ![u,v])
    (hprim : ∀ w ∈ phaseField (⊥ : FieldOver k Ω) u v, D w ≠ 1)
    (heig : ∀ w ∈ phaseField (⊥ : FieldOver k Ω) u v, ∀ a : k,
      D w = a • w → w ∈ (⊥ : FieldOver k Ω)) :
    AB D ⊥ u v := by
  refine ⟨phaseClosed n hu hv, hi, ?_⟩
  intro W hfin hW hD
  let W' := W.restrictScalars k
  have hfin' : FiniteDimensional k W' :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hfin).restrictScalars (R := k))
  have hne (y : Ω) (hy : y ∈ W') : D.toLinearMap y ≠ 1 := hprim y (hW y hy)
  have hev (y : Ω) (hy : y ∈ W') (a : k) (h : D.toLinearMap y = a • y) :
      ∃ c : k, y = c • (1 : Ω) := by
    obtain ⟨c, he⟩ := mem_bot.mp (heig y (hW y hy) a h)
    exact ⟨c, by rw [Algebra.smul_def, mul_one, he]⟩
  intro y hy
  obtain ⟨c, h⟩ := stableSpace D.toLinearMap 1 W' hne hev hD y hy
  rw [h, Algebra.smul_def, mul_one]
  exact IntermediateField.algebraMap_mem _ _


/-- Combined reduction, with all remaining differential-field inputs explicit.
Only the two phase equations, the claims of 4.4 and 4.9 and the definition
of the logarithmic slope are used after D(x)=1. -/
theorem exclusionFromPhaseData [CharZero Ω] [IsAlgClosed k] {x theta : Ω}
    (n : k) (hx : D x = 1) (slope : v = -(x * D theta) / theta)
    (hu : (x • D) u = u * (3 - u - algebraMap k Ω n * v))
    (hv : (x • D) v = v * (u + v - 1))
    (hi : AlgebraicIndependent (⊥ : FieldOver k Ω) ![u,v])
    (hprim : ∀ w ∈ phaseField (⊥ : FieldOver k Ω) u v, (x • D) w ≠ 1)
    (heig : ∀ w ∈ phaseField (⊥ : FieldOver k Ω) u v, ∀ a : k,
      (x • D) w = a • w → w ∈ (⊥ : FieldOver k Ω)) :
    ∀ T, Tower D (IntermediateField.adjoin k {x}) T → theta ∉ T := by
  intro T tower
  exact noLiouvillianFromSlope hx slope (baseAB n hu hv hi hprim heig) tower

end LaneEmden
