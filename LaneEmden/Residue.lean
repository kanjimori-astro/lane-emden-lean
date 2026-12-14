module

public import LaneEmden.FiniteStep

@[expose] public section

/-! Elementary residues in a rational function field, without completing it.
A witness is a numerator and a denominator that is a unit at zero. -/
namespace LaneEmden
open IntermediateField Polynomial
noncomputable section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
variable {M L : FieldOver k Ω} {s w y a b : Ω}

def atZero (L : FieldOver k Ω) : L[X] →+* Ω :=
  (algebraMap L Ω).comp constantCoeff

def RegularAt (L : FieldOver k Ω) (s w a : Ω) : Prop :=
  ∃ p q : L[X], atZero L q ≠ 0 ∧
    aeval s p = w * aeval s q ∧ atZero L p = a * atZero L q

theorem RegularAt.const (s : Ω) (ha : a ∈ L) : RegularAt L s a a := by
  refine ⟨C ⟨a,ha⟩, 1, by simp, ?_, ?_⟩
  · rw [aeval_C, map_one, mul_one]; rfl
  · rw [map_one,mul_one]
    simp [atZero]

theorem RegularAt.variable (L : FieldOver k Ω) (s : Ω) : RegularAt L s s 0 := by
  exact ⟨X,1,by simp,by simp,by simp [atZero]⟩

theorem RegularAt.mem (h : RegularAt L s w a) : a ∈ L := by
  obtain ⟨p,q,hq,_,he⟩ := h
  rw [(eq_div_iff hq).mpr he.symm]
  exact L.div_mem (constantCoeff p).property (constantCoeff q).property

theorem RegularAt.zero (ht : Transcendental L s) (h : RegularAt L s 0 a) : a = 0 := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  have p0 : p = 0 := (transcendental_iff_injective.mp ht) (by simpa only [zero_mul,map_zero] using hp)
  rw [p0,map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hq

theorem RegularAt.add (h : RegularAt L s w a) (h' : RegularAt L s y b) :
    RegularAt L s (w+y) (a+b) := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  obtain ⟨r,t,ht,hr,hf⟩ := h'
  refine ⟨p*t+r*q,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,?_,?_⟩
  · simp only [map_add,map_mul,hp,hr]; ring
  · simp only [map_add,map_mul,he,hf]; ring

theorem RegularAt.mul (h : RegularAt L s w a) (h' : RegularAt L s y b) :
    RegularAt L s (w*y) (a*b) := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  obtain ⟨r,t,ht,hr,hf⟩ := h'
  refine ⟨p*r,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,?_,?_⟩
  · simp only [map_mul,hp,hr]; ring
  · simp only [map_mul,he,hf]; ring

theorem RegularAt.up (h : RegularAt M s w a) (hle : M ≤ L) : RegularAt L s w a := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  let f := (IntermediateField.inclusion hle).toRingHom
  have heval (r : M[X]) : aeval s (r.map f) = aeval s r := by
    rw [aeval_def, eval₂_map, aeval_def]; rfl
  have h0 (r : M[X]) : atZero L (r.map f) = atZero M r := by
    simp only [atZero, RingHom.comp_apply, constantCoeff_apply,coeff_map]
    rfl
  exact ⟨p.map f,q.map f, by rwa [h0],by rwa [heval,heval],by rwa [h0,h0]⟩

theorem RegularAt.raise (h : RegularAt L s w a) {m n : ℤ} (hle : m ≤ n) :
    ∃ c : Ω, (c = 0 ∨ c = a) ∧ RegularAt L s (s^(n-m) * w) c := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨a,Or.inr rfl,by simpa using h⟩
  obtain ⟨d,hd⟩ : ∃ d : ℕ, n-m = ((d+1 : ℕ) : ℤ) := ⟨(n-m-1).toNat,by omega⟩
  have hpow : ∀ j : ℕ, RegularAt L s (s^(j+1)) 0 := by
    intro j
    induction j with
    | zero => simpa using RegularAt.variable L s
    | succ j ih =>
      rw [pow_succ]
      simpa using ih.mul (RegularAt.variable L s)
  exact ⟨0, Or.inl rfl, by rw [hd,zpow_natCast]; simpa using (hpow d).mul h⟩

/-- Strip the exact multiplicities of the numerator and denominator at 0. -/
theorem normalizeRational (hs : Transcendental L s) (hw : w ∈ extend L s) (hne : w ≠ 0) :
    ∃ n : ℤ, ∃ a : Ω, a ≠ 0 ∧ RegularAt L s (s^n*w) a := by
  have hmem : w ∈ IntermediateField.adjoin L {s} := by
    rw [show extend L s = (IntermediateField.adjoin L {s}).restrictScalars k from
      (restrictScalars_adjoin_eq_sup k L {s}).symm] at hw
    exact hw
  obtain ⟨p,q,e⟩ := (mem_adjoin_simple_iff L w).mp hmem
  have hp : p ≠ 0 := by rintro rfl; simp [e] at hne
  have hq : q ≠ 0 := by rintro rfl; simp [e] at hne
  have split (f : L[X]) (hf : f ≠ 0) :
      ∃ i : ℕ, ∃ g : L[X], f = X^i*g ∧ atZero L g ≠ 0 := by
    obtain ⟨g,hg,hn⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf 0
    refine ⟨_,g,by simpa using hg,?_⟩
    simp only [map_zero,sub_zero,X_dvd_iff] at hn
    exact (map_ne_zero_iff (algebraMap L Ω) (RingHom.injective _)).mpr hn
  obtain ⟨i,r,hr,hr0⟩ := split p hp
  obtain ⟨j,t,ht,ht0⟩ := split q hq
  have t0 : aeval s t ≠ 0 := by
    intro h
    have h' := (transcendental_iff_injective.mp hs) (show aeval s t = aeval s (0 : L[X]) by simpa)
    exact ht0 (by rw [h',map_zero])
  refine ⟨(j:ℤ)-i,atZero L r / atZero L t, div_ne_zero hr0 ht0, r,t,ht0,?_,
    (div_mul_cancel₀ _ ht0).symm⟩
  rw [e,hr,ht,map_mul,map_mul,map_pow,map_pow,aeval_X,zpow_sub₀ hs.ne_zero,
    zpow_natCast,zpow_natCast]
  have hs0 := hs.ne_zero
  field_simp

end
end LaneEmden
