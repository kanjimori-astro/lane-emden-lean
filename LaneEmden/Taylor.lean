module

public import LaneEmden.Symmetry
public import LaneEmden.Recurrence

@[expose] public section

namespace LaneEmden.Plane
open Metric Filter Asymptotics
open scoped Topology
noncomputable section
variable {n r : ℝ} {f : ℂ → ℂ}

def coeffAtZero (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial:ℂ)

theorem Central.coefficientRecurrence (h : Central n r f) (k : ℕ) :
    coeffAtZero f (k+2) =
      -(coeffAtZero (profilePower n f) k) / (((k:ℂ)+2)*((k:ℂ)+3)) := by
  have h1 : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h2 : (k:ℂ)+2 ≠ 0 := by exact_mod_cast (show k+2 ≠ 0 by omega)
  have h3 : (k:ℂ)+3 ≠ 0 := by exact_mod_cast (show k+3 ≠ 0 by omega)
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  unfold coeffAtZero
  rw [Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  rw [show (k:ℂ)+1+1 = (k:ℂ)+2 by ring]
  field_simp
  linear_combination h.recurrence k

theorem Central.coefficientReal (h : Central n r f) (k : ℕ) :
    coeffAtZero f k = (realCoeff f k : ℂ) := by
  rw [realCoeff,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.conj_eq_iff_re.mp (h.realDerivative k),coeffAtZero]

theorem Central.coefficientOdd (h : Central n r f) {k : ℕ} (hk : Odd k) :
    coeffAtZero f k = 0 := by
  rw [coeffAtZero,h.oddDerivative hk,zero_div]

/-- The diagonal entries of the analytic power series are its ordinary
one-variable Taylor coefficients multiplied by the corresponding powers. -/
theorem diagonalTaylor {p : FormalMultilinearSeries ℂ ℂ ℂ} {R : ENNReal}
    (hp : HasFPowerSeriesOnBall f p 0 R) (k : ℕ) (z : ℂ) :
    (p k fun _ => z) = coeffAtZero f k * z^k := by
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [coeffAtZero,div_mul_eq_mul_div]
  apply (eq_div_iff hf).mpr
  rw [mul_comm,← nsmul_eq_mul,hp.factorial_smul,mul_comm]
  simpa only [iteratedDeriv_eq_iteratedFDeriv,smul_eq_mul,mul_one,Finset.prod_const,
    Finset.card_fin] using
    ((iteratedFDeriv ℂ k f 0).map_smul_univ (fun _ => z) (fun _ => 1))

theorem Central.sixthOrder (h : Central n r f) :
    (fun z : ℂ => f z - (1 - z^2/6 + (n:ℂ)*z^4/120)) =O[𝓝 0] (fun z => ‖z‖^6) := by
  obtain ⟨p,R,hp⟩ := h.analytic 0 (mem_ball_self h.pos)
  have a0 : coeffAtZero f 0 = 1 := by simp [coeffAtZero,h.value]
  have a1 := h.coefficientOdd (show Odd 1 by decide)
  have a2 : coeffAtZero f 2 = -1/6 := by
    rw [coeffAtZero,h.second]
    norm_num [Nat.factorial]
  have a3 := h.coefficientOdd (show Odd 3 by decide)
  have a4 : coeffAtZero f 4 = (n:ℂ)/120 := by
    rw [coeffAtZero,h.fourth]
    norm_num [Nat.factorial]
    ring
  have a5 := h.coefficientOdd (show Odd 5 by decide)
  have eq (z : ℂ) : p.partialSum 6 z = 1 - z^2/6 + (n:ℂ)*z^4/120 := by
    simp only [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,
      Finset.sum_range_zero,diagonalTaylor hp,a0,a1,a2,a3,a4,a5]
    ring
  simpa only [zero_add,eq] using hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 6

end
end LaneEmden.Plane
