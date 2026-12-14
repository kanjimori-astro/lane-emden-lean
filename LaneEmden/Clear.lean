module

public import LaneEmden.Independence

@[expose] public section

/-! Clearing a common denominator before comparing coefficients. -/
namespace LaneEmden
open IntermediateField MvPolynomial
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
variable {ι σ : Type*}

private theorem clearFamily (z : σ → Ω) (a : ι → Ω)
    (ha : ∀ i, a i ∈ IntermediateField.adjoin K (Set.range z))
    (s : Finset ι) :
    ∃ q : MvPolynomial σ K, aeval z q ≠ 0 ∧
      ∀ i ∈ s, ∃ p : MvPolynomial σ K, aeval z p = aeval z q * a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨q, hq, h⟩ := ih
    have hj : ∃ p r : MvPolynomial σ K,
        aeval z r ≠ 0 ∧ aeval z p = aeval z r * a j := by
      obtain ⟨p, r, e⟩ := (mem_adjoin_range_iff K z (a j)).mp (ha j)
      by_cases hr : aeval z r = 0
      · exact ⟨0, 1, by simp, by simp [e, hr]⟩
      exact ⟨p, r, hr, by rw [e, mul_div_cancel₀ _ hr]⟩
    obtain ⟨p,r,hr,he⟩ := hj
    refine ⟨q*r, by rw [map_mul]; exact mul_ne_zero hq hr, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨q*p, by rw [map_mul, map_mul, he, mul_assoc]⟩
    obtain ⟨f, hf⟩ := h i hi
    exact ⟨f*r, by rw [map_mul, map_mul, hf, mul_right_comm]⟩


/-- Independence over K persists over K(z) if z remains algebraically
independent over the larger coefficient field N. -/
theorem independentCoeffs [Fintype ι] {N : IntermediateField K Ω}
    {z : σ → Ω} (hz : AlgebraicIndependent N z)
    {b : ι → N} (hb : LinearIndependent K b)
    (a : ι → Ω) (ha : ∀ i, a i ∈ IntermediateField.adjoin K (Set.range z))
    (hzero : ∑ i, (b i : Ω) * a i = 0) : ∀ i, a i = 0 := by
  classical
  obtain ⟨q,hq,h⟩ := clearFamily z a ha Finset.univ
  choose p hp using fun i => h i (Finset.mem_univ i)
  let P : MvPolynomial σ N :=
    ∑ i, C (b i) * MvPolynomial.map (algebraMap K N) (p i)
  have base (f : MvPolynomial σ K) :
      aeval z (MvPolynomial.map (algebraMap K N) f) = aeval z f := by
    exact aeval_map_algebraMap N z f
  have vanish : P = 0 := by
    apply hz
    simp only [P, map_sum, map_mul, aeval_C, base, hp, map_zero]
    rw [← mul_zero (aeval z q), ← hzero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _
  have pc (m : σ →₀ ℕ) : ∀ i, (p i).coeff m = 0 := by
    apply Fintype.linearIndependent_iff.mp hb
    have e := congrArg (fun f : MvPolynomial σ N => f.coeff m) vanish
    simp only [P, coeff_sum, coeff_C_mul, coeff_map] at e
    simpa [Algebra.smul_def, mul_comm] using e
  intro i
  have e : p i = 0 := by ext m; exact pc m i
  have ee := hp i
  rw [e, map_zero] at ee
  exact (mul_eq_zero.mp ee.symm).resolve_left hq

end LaneEmden
