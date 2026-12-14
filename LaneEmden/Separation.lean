module

public import LaneEmden.Residue

@[expose] public section

/-! Normalize a finite relation simultaneously.  The same argument will
both bound the dimension of the residue space and descend rational functions. -/
namespace LaneEmden
open IntermediateField Module
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
variable {M L : FieldOver k Ω} {s : Ω} {ι : Type*}

theorem RegularAt.sum (I : Finset ι) {f g : ι → Ω}
    (h : ∀ i ∈ I, RegularAt L s (f i) (g i)) :
    RegularAt L s (∑ i ∈ I, f i) (∑ i ∈ I, g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using RegularAt.const s (zero_mem L)
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem separateResidues (hs : Transcendental L s)
    {a y : ι → Ω} (ha : LinearIndependent M a)
    (hy : ∀ i, RegularAt L s (y i) (a i)) (I : Finset ι) (x : ι → Ω)
    (hn : ∀ i ∈ I, x i ≠ 0 →
      ∃ m : ℤ, ∃ b ∈ M, b ≠ 0 ∧ RegularAt L s (s^m * x i) b)
    (he : ∑ i ∈ I, x i * y i = 0) : ∀ i ∈ I, x i = 0 := by
  classical
  intro i hi
  by_contra hne
  let J := I.filter fun j => x j ≠ 0
  have jiff (j : ι) : j ∈ J ↔ j ∈ I ∧ x j ≠ 0 := Finset.mem_filter
  have gen (j : ι) : ∃ m : ℤ, ∃ b : M, j ∈ J →
      (b : Ω) ≠ 0 ∧ RegularAt L s (s^m*x j) b := by
    by_cases hj : j ∈ J
    · obtain ⟨m,b,hb,hne',h⟩ := hn j ((jiff j).mp hj).1 ((jiff j).mp hj).2
      exact ⟨m,⟨b,hb⟩,fun _ => ⟨hne',h⟩⟩
    exact ⟨0,0,fun h => False.elim (hj h)⟩
  choose m b hb using gen
  obtain ⟨j,hj,hm⟩ := J.exists_max_image m ⟨i,(jiff i).mpr ⟨hi,hne⟩⟩
  have witness (r : ι) : ∃ c : M,
      (r ∈ I → RegularAt L s (s^(m j)*x r) c) ∧ (r = j → (c : Ω) ≠ 0) := by
    by_cases h : r = j
    · subst r
      exact ⟨b j,fun _ => (hb j hj).2,fun _ => (hb j hj).1⟩
    by_cases hr : r ∈ J
    · obtain ⟨c,hc,reg⟩ := (hb r hr).2.raise (hm r hr)
      have hcM : c ∈ M := by
        rcases hc with hh | hh <;> rw [hh]
        · exact zero_mem M
        · exact (b r).property
      rw [← mul_assoc, ← zpow_add₀ hs.ne_zero, sub_add_cancel] at reg
      exact ⟨⟨c,hcM⟩,fun _ => reg,fun z => False.elim (h z)⟩
    refine ⟨0,?_,fun z => False.elim (h z)⟩
    intro hrI
    have hx : x r = 0 := Classical.byContradiction fun hxr => hr ((jiff r).mpr ⟨hrI,hxr⟩)
    rw [hx,mul_zero]
    exact RegularAt.const s (zero_mem L)
  choose c hc using witness
  have sum : RegularAt L s (∑ r ∈ I, s^(m j)*x r*y r)
      (∑ r ∈ I, c r • a r) :=
    RegularAt.sum I fun r hr => ((hc r).1 hr).mul (hy r)
  simp only [mul_assoc,← Finset.mul_sum,he,mul_zero] at sum
  have ez := linearIndependent_iff'.mp ha I c (sum.zero hs) j ((jiff j).mp hj).1
  exact (hc j).2 rfl (by rw [ez];rfl)

theorem liftResidueIndependence (hle : M ≤ L) (hs : Transcendental L s)
    (hm : Transcendental M s) {a y : ι → Ω} (ha : LinearIndependent M a)
    (hy : ∀ i, RegularAt L s (y i) (a i)) :
    LinearIndependent (extend M s) y := by
  rw [linearIndependent_iff']
  intro I c he i hi
  apply Subtype.ext
  refine separateResidues hs ha hy I (fun j => (c j : Ω)) ?_ he i hi
  intro j _ h
  obtain ⟨m,b,hb,hr⟩ := normalizeRational hm (c j).property h
  exact ⟨m,b,hr.mem,hb,hr.up hle⟩

end LaneEmden
