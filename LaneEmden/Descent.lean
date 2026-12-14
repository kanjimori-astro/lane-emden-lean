module

public import LaneEmden.ResidueSpace

@[expose] public section

/-! Rational descent by comparing a finite collection of monomials. -/
namespace LaneEmden
open IntermediateField MvPolynomial Module
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
variable {M L N : FieldOver k Ω} {s w u v : Ω} {D : Derivation k Ω Ω}

private theorem evalOnSupport {σ : Type*} (z : σ → Ω)
    (p : MvPolynomial σ N) (I : Finset (σ →₀ ℕ)) (hp : p.support ⊆ I) :
    ∑ i ∈ I, (p.coeff i : Ω) * i.prod (fun j n => z j ^ n) = aeval z p := by
  classical
  have he := congrArg (aeval z) p.as_sum
  rw [he, map_sum]
  symm
  apply Finset.sum_congr rfl (fun _ _ => aeval_monomial z _ _) |>.trans
  refine Finset.sum_subset hp ?_
  intro i _ hi
  rw [notMem_support_iff.mp hi]
  simp

/-- Monomials with coefficients in M remain separated by functions of W:
normalize the whole finite relation at once, then take residues. -/
theorem rationalDescent {σ : Type*} {z : σ → Ω} (hz : AlgebraicIndependent M z)
    (hzL : ∀ i, z i ∈ L)
    (hs : Transcendental L s) (hw : w ∈ IntermediateField.adjoin N (Set.range z))
    (hnorm : ∀ a b : N, (a : Ω)*w - b ≠ 0 →
      ∃ m : ℤ, ∃ c ∈ M, c ≠ 0 ∧ RegularAt L s (s^m*((a : Ω)*w - b)) c) :
    w ∈ N := by
  classical
  let y := fun i : σ →₀ ℕ => i.prod fun j n => z j ^ n
  have hy : LinearIndependent M y := by
    have h := (basisMonomials σ M).linearIndependent.map' (aeval z).toLinearMap
      (LinearMap.ker_eq_bot.mpr hz)
    simpa only [coe_basisMonomials, Function.comp_def, AlgHom.toLinearMap_apply,
      aeval_monomial,map_one,one_mul,y] using h
  have hreg (i : σ →₀ ℕ) : RegularAt L s (y i) (y i) := by
    apply RegularAt.const
    exact L.prod_mem fun j _ => L.toSubalgebra.pow_mem (hzL j) (i j)
  obtain ⟨p,q,eq⟩ := (mem_adjoin_range_iff N z w).mp hw
  by_cases hq : aeval z q = 0
  · rw [eq,hq,div_zero]; exact zero_mem N
  let I := q.support ∪ p.support
  have qe := evalOnSupport z q I Finset.subset_union_left
  have pe := evalOnSupport z p I Finset.subset_union_right
  let x := fun i => (q.coeff i : Ω)*w - p.coeff i
  have hsum : ∑ i ∈ I, x i * y i = 0 := by
    simp only [x,sub_mul,Finset.sum_sub_distrib]
    have mul : ∀ i, (q.coeff i : Ω)*w*y i = (q.coeff i : Ω)*y i*w :=
      fun i => mul_right_comm _ _ _
    simp only [mul, ← Finset.sum_mul]
    unfold y
    rw [qe,pe,eq,mul_div_cancel₀ _ hq,sub_self]
  have hzero := separateResidues hs hy hreg I x
    (fun i _ => hnorm (q.coeff i) (p.coeff i)) hsum
  have hq' : q ≠ 0 := fun e => hq (by rw [e,map_zero])
  obtain ⟨i,hi⟩ := support_nonempty.mpr hq'
  have hn : (q.coeff i : Ω) ≠ 0 := by
    exact_mod_cast (mem_support_iff.mp hi)
  have e : (q.coeff i : Ω)*w = p.coeff i :=
    sub_eq_zero.mp (hzero i (Finset.mem_union_left _ hi))
  rw [← mul_div_cancel_left₀ w hn,e]
  exact N.div_mem (p.coeff i).property (q.coeff i).property

/-- Adding the constants to W costs at most one dimension. -/
theorem withOne (hc : Closed D N) {W : Submodule N Ω}
    (hf : FiniteDimensional N W) (hd : ∀ y ∈ W, D y ∈ W) :
    ∃ S : Submodule N Ω, FiniteDimensional N S ∧ W ≤ S ∧ (1 : Ω) ∈ S ∧
      ∀ y ∈ S, D y ∈ S := by
  let A := Submodule.span N ({1} : Set Ω)
  let S := W ⊔ A
  have le : W ≤ S := le_sup_left
  have le' : A ≤ S := le_sup_right
  have ha : ∀ y ∈ A, D y ∈ A := by
    apply closedSpan hc
    rintro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy,D.map_one_eq_zero]
    exact A.zero_mem
  refine ⟨S,Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hf).sup
    (Submodule.fg_span_singleton _)),le,le' (Submodule.subset_span rfl),?_⟩
  intro y hy
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add]
  exact S.add_mem (le (hd x hx)) (le' (ha z hz))

/-- Lemma 5.14(B) in the coordinate s.  Its derivative must be a polynomial
in s with zero constant coefficient. -/
theorem AB.transStable (h : AB D M u v)
    (hs : Transcendental (phaseField M u v) s) (hm : Transcendental M s)
    (hc : Closed D (extend M s))
    (ds : ∃ R : Polynomial (phaseField M u v),
      Polynomial.aeval s R = D s ∧ atZero (phaseField M u v) R = 0)
    (W : Submodule (extend M s) Ω) (hf : FiniteDimensional (extend M s) W)
    (hw : ∀ w ∈ W, w ∈ phaseField (extend M s) u v) (hd : ∀ w ∈ W, D w ∈ W) :
    ∀ w ∈ W, w ∈ extend M s := by
  let L := phaseField M u v
  let N := extend M s
  obtain ⟨S,hfin,le,hone,hdS⟩ := withOne hc hf hd
  have hzL : ∀ i, ![u,v] i ∈ L := by
    intro i
    unfold L
    rw [phase_as_adjoin]
    exact IntermediateField.subset_adjoin M _ (Set.mem_range_self i)
  intro w hW
  have H := hw w hW
  rw [phase_as_adjoin] at H
  refine rationalDescent (N := N) h.indep hzL hs H ?_
  intro a b hne
  have hmem : (a : Ω)*w - b ∈ phaseField N u v := by
    have hle : N ≤ phaseField N u v := le_sup_left
    exact IntermediateField.sub_mem _ (IntermediateField.mul_mem _ (hle a.property) (hw w hW))
      (hle b.property)
  unfold N at hmem
  rw [phase_extend] at hmem
  obtain ⟨m,c,cn,reg⟩ := normalizeRational hs hmem hne
  have smem : s ∈ N := (show IntermediateField.adjoin k {s} ≤ N from le_sup_right)
    (mem_adjoin_simple_self k s)
  have hb : (b : Ω) ∈ S := by
    have e : (b : Ω)*1 ∈ S := S.smul_mem b hone
    simpa using e
  have sm : s^m ∈ N := N.pow_mem smem m
  have hsm : s^m * ((a : Ω)*w - b) ∈ S :=
    S.smul_mem (⟨_, sm⟩ : N) (S.sub_mem (S.smul_mem a (le hW)) hb)
  exact ⟨m,c,h.residue_mem hs hm ds hfin hdS hsm reg,cn,reg⟩

end LaneEmden
