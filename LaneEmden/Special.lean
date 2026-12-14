module

public import LaneEmden.Values

@[expose] public section

namespace LaneEmden.Plane
open IntermediateField
noncomputable section
variable {w x : Origin}

theorem zeroFormula (hx : CenterValue x 0) (dx : delta x = 1) (hn : x ≠ 0)
    (hw : CenterValue w 1) (hy : CenterValue (delta w) 0)
    (e : x * delta (delta w) + 2 * delta w + x * w^0 = 0) :
    w = 1 - x^2/6 := by
  rw [pow_zero,mul_one] at e
  have c2 : delta 2 = 0 := by simpa only [map_ofNat] using delta.map_algebraMap (2:ℂ)
  have c6 : delta 6 = 0 := by simpa only [map_ofNat] using delta.map_algebraMap (6:ℂ)
  have v2 : CenterValue 2 2 := by simpa only [map_ofNat] using CenterValue.const 2
  have v6 : CenterValue 6 6 := by simpa only [map_ofNat] using CenterValue.const 6
  have a := ((v2.mul (hw.add (hx.mul hy))).add (hx.pow 2)).identify (by
    simp only [map_add,delta.leibniz,delta.leibniz_pow,dx,c2,smul_eq_mul]
    norm_num [nsmul_eq_mul]
    linear_combination 2 * e)
  norm_num [map_ofNat] at a
  have e0 : delta (6*x*w + x^3) = 6 := by
    simp only [map_add,delta.leibniz,delta.leibniz_pow,dx,c6,smul_eq_mul]
    norm_num [nsmul_eq_mul]
    linear_combination 3 * a
  have neg : CenterValue ((-6:Origin)*x) 0 := by
    simpa only [map_neg,map_ofNat,mul_zero] using (CenterValue.const (-6)).mul hx
  have c := ((((v6.mul hx).mul hw).add (hx.pow 3)).add neg).identify (by
    rw [map_add,e0,delta.leibniz,dx,map_neg,c6,smul_eq_mul,smul_eq_mul]
    ring)
  norm_num at c
  apply mul_left_cancel₀ hn
  linear_combination c / 6

/-- The critical index admits a first integral with zero central value. -/
theorem fiveIntegral (hx : CenterValue x 0) (dx : delta x = 1) (hn : x ≠ 0)
    (hw : CenterValue w 1) (hy : CenterValue (delta w) 0)
    (e : x * delta (delta w) + 2 * delta w + x * w^5 = 0) :
    3*delta w*(w+x*delta w) + x*w^6 = 0 := by
  have c3 : delta 3 = 0 := by simpa only [map_ofNat] using delta.map_algebraMap (3:ℂ)
  have v3 : CenterValue 3 3 := by simpa only [map_ofNat] using CenterValue.const 3
  have c := ((((v3.mul (hx.pow 3)).mul (hy.pow 2)).add
    (((v3.mul (hx.pow 2)).mul hw).mul hy)).add ((hx.pow 3).mul (hw.pow 6))).identify (by
      simp only [map_add,delta.leibniz,delta.leibniz_pow,dx,c3,smul_eq_mul]
      norm_num [nsmul_eq_mul]
      linear_combination (6*x^2*delta w + 3*x*w) * e)
  norm_num at c
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination c

theorem fiveFormula (hx : CenterValue x 0) (dx : delta x = 1) (hn : x ≠ 0)
    (hw : CenterValue w 1) (hy : CenterValue (delta w) 0) (hw0 : w ≠ 0)
    (e : x * delta (delta w) + 2 * delta w + x * w^5 = 0) :
    w^2 * (3+x^2) = 3 := by
  have hi := fiveIntegral hx dx hn hw hy e
  have c := ((hw.add (hx.mul hy)).div (hw.pow 3) (by norm_num)).identify (by
    rw [delta.leibniz_div,smul_eq_mul]
    apply mul_eq_zero_of_right
    simp only [map_add,delta.leibniz,delta.leibniz_pow,dx,smul_eq_mul]
    norm_num [nsmul_eq_mul]
    linear_combination w^3 * e - w^2 * hi)
  norm_num at c
  have rel := (div_eq_iff (pow_ne_zero 3 hw0)).mp c
  have y : 3*delta w + x*w^3 = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hw0)
    linear_combination hi - 3*delta w*rel
  apply mul_left_cancel₀ hw0
  linear_combination x*y - 3*rel

end
end LaneEmden.Plane
