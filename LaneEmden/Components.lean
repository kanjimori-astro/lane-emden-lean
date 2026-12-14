module

public import LaneEmden.Clear

@[expose] public section

/-! Coordinates with respect to a basis of a finite coefficient extension. -/
namespace LaneEmden
open IntermediateField Module
noncomputable section
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
variable {ι : Type*} [Fintype ι] {N : IntermediateField K Ω}
variable (b : Basis ι K N)

/-- Elements representable with all coordinates in the given subspace. -/
def packets (S : Submodule K Ω) : Submodule K Ω where
  carrier := {x | ∃ a : ι → Ω, (∀ i, a i ∈ S) ∧ ∑ i, (b i : Ω) * a i = x}
  zero_mem' := ⟨fun _ => 0, fun _ => S.zero_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,rfl⟩ ⟨c,hc,rfl⟩
    exact ⟨fun i => a i + c i, fun i => S.add_mem (ha i) (hc i),
      by simp [mul_add,Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c x ⟨a,ha,rfl⟩
    exact ⟨fun i => c • a i, fun i => S.smul_mem c (ha i),
      by simp only [Finset.smul_sum, mul_smul_comm]⟩

theorem packetTerm {S : Submodule K Ω} {x y : Ω}
    (hx : x ∈ N) (hy : y ∈ S) : x*y ∈ packets b S := by
  let c : ι → K := fun i => b.repr (⟨x,hx⟩ : N) i
  have e : ∑ i, c i • (b i : Ω) = x := by
    have e := congrArg (fun z : N => (z : Ω)) (b.sum_repr (⟨x,hx⟩ : N))
    rw [N.coe_sum] at e
    exact e
  refine ⟨fun i => c i • y, fun i => S.smul_mem (c i) hy, ?_⟩
  rw [← e, Finset.sum_mul]
  simp only [smul_mul_assoc, mul_smul_comm]

theorem packetScale {S : Submodule K Ω} {x y : Ω}
    (hx : x ∈ N) (hy : y ∈ packets b S) : x*y ∈ packets b S := by
  obtain ⟨a,ha,rfl⟩ := hy
  rw [Finset.mul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [← mul_assoc]
  exact packetTerm b (N.mul_mem hx (b i).property) (ha i)

/-- The simple algebraic extension of L by t is spanned over L by b. -/
theorem packetExpand {L : IntermediateField K Ω} {t x : Ω}
    (ht : IsAlgebraic K t) (htN : t ∈ N)
    (hx : x ∈ IntermediateField.adjoin L {t}) :
    x ∈ packets b L.toSubalgebra.toSubmodule := by
  let S := L.toSubalgebra.toSubmodule
  have hAlg : IsAlgebraic L t := IsAlgebraic.tower_top _ ht
  have hx' : x ∈ Algebra.adjoin L ({t} : Set Ω) := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hAlg]
    exact hx
  have h : ∀ w ∈ packets b S, x*w ∈ packets b S := by
    refine Algebra.adjoin_induction
      (p := fun y _ => ∀ w ∈ packets b S, y*w ∈ packets b S) ?_ ?_ ?_ ?_ hx'
    · rintro y hy w hw
      rw [Set.mem_singleton_iff] at hy
      exact packetScale b (hy.symm ▸ htN) hw
    · rintro c w ⟨a,ha,rfl⟩
      refine ⟨fun i => (c : Ω) * a i, fun i => L.mul_mem c.property (ha i), ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    · intro y z _ _ hy hz w hw
      rw [add_mul]
      exact Submodule.add_mem _ (hy w hw) (hz w hw)
    · intro y z _ _ hy hz w hw
      rw [mul_assoc]
      exact hy _ (hz w hw)
  have one : (1 : Ω) ∈ packets b S := by
    simpa only [mul_one] using packetTerm b (S := S) (one_mem N) (show (1 : Ω) ∈ S from one_mem L)
  simpa only [mul_one] using h 1 one

/-- Compare an arbitrary expansion with one whose coefficients belong to S. -/
theorem packetRead {σ : Type*} {z : σ → Ω}
    (hz : AlgebraicIndependent N z)
    {S : Submodule K Ω} (hs : ∀ x ∈ S, x ∈ IntermediateField.adjoin K (Set.range z))
    {a : ι → Ω} (ha : ∀ i, a i ∈ IntermediateField.adjoin K (Set.range z))
    (hx : ∑ i, (b i : Ω) * a i ∈ packets b S) : ∀ i, a i ∈ S := by
  obtain ⟨c,hc,e⟩ := hx
  have h := independentCoeffs hz b.linearIndependent (fun i => c i - a i)
    (fun i => IntermediateField.sub_mem _ (hs _ (hc i)) (ha i))
    (by simp only [mul_sub, Finset.sum_sub_distrib, e, sub_self])
  intro i
  rw [← sub_eq_zero.mp (h i)]
  exact hc i

end
end LaneEmden
