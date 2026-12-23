import Mathlib
import Target

def foltzAlphaLow : ℚ := 6584789484624083543125231736539842220134909857 / 10 ^ 46

def foltzAlphaHigh : ℚ := 6584789484624083543125231736539842220134909858 / 10 ^ 46

private def tLow : ℚ := 173205080756887729352744634150587236694280525381038062805580697945 / (3 * 10 ^ 65)

private def tHigh : ℚ := 173205080756887729352744634150587236694280525381038062805580697946 / (3 * 10 ^ 65)

private def seriesPart : ℚ := ∑ i ∈ Finset.range 105, (1 / 3 : ℚ) ^ i / (2 * i + 1)

private def seriesTail : ℚ := (1 / 3 : ℚ) ^ 105 * (3 / 2)

private theorem series_low : foltzAlphaLow < tLow * seriesPart := by decide +kernel

private theorem series_high : tHigh * (seriesPart + seriesTail) < foltzAlphaHigh := by decide +kernel

theorem foltz_alpha_enclosure :
    (foltzAlphaLow : ℝ) < foltzL / 2 ∧ foltzL / 2 < (foltzAlphaHigh : ℝ) := by
  let t := Real.sqrt (3 : ℝ) / 3
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ht : 0 < t := by dsimp [t]; positivity
  have hsq : t ^ 2 = 1 / 3 := by
    dsimp [t]
    linear_combination hsqrt / 9
  have htu0 : 0 ≤ (tHigh : ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ tHigh)
  have htlSq : (tLow : ℝ) ^ 2 < 1 / 3 := by
    have h : ((tLow ^ 2 : ℚ) : ℝ) < ((1 / 3 : ℚ) : ℝ) := by
      exact_mod_cast (by decide +kernel : tLow ^ 2 < 1 / 3)
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
  have htuSq : 1 / 3 < (tHigh : ℝ) ^ 2 := by
    have h : ((1 / 3 : ℚ) : ℝ) < ((tHigh ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast (by decide +kernel : 1 / 3 < tHigh ^ 2)
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
  have htl : (tLow : ℝ) < t := by
    by_contra! h
    linarith [pow_le_pow_left₀ ht.le h 2]
  have htu : t < (tHigh : ℝ) := by
    by_contra! h
    linarith [pow_le_pow_left₀ htu0 h 2]
  have ht₁ : t < 1 := by nlinarith
  have hratio : (1 + t) / (1 - t) = 2 + Real.sqrt (3 : ℝ) := by
    apply (div_eq_iff (by linarith : 1 - t ≠ 0)).mpr
    dsimp [t]
    linear_combination hsqrt / 3
  have hseries :
      (∑ i ∈ Finset.range 105, t ^ (2 * i + 1) / (2 * i + 1)) = t * (seriesPart : ℝ) := by
    simp only [seriesPart, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_add, pow_mul, hsq, pow_one]
    ring
  have htail : t ^ (2 * 105 + 1) / (1 - t ^ 2) = t * (seriesTail : ℝ) := by
    rw [pow_add, pow_mul, hsq, pow_one]
    push_cast [seriesTail]
    ring
  have hrealLo := Real.sum_range_le_log_div ht.le ht₁ 105
  have hrealHi := Real.log_div_le_sum_range_add ht.le ht₁ 105
  rw [hseries, hratio] at hrealLo
  rw [hseries, htail, hratio, ← mul_add] at hrealHi
  have hsNonneg : 0 ≤ (seriesPart : ℝ) := by
    simp only [seriesPart, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have htailNonneg : 0 ≤ (seriesTail : ℝ) := by push_cast [seriesTail]; positivity
  have hL : (foltzAlphaLow : ℝ) < (tLow : ℝ) * (seriesPart : ℝ) := by exact_mod_cast series_low
  have hU : (tHigh : ℝ) * ((seriesPart : ℝ) + (seriesTail : ℝ)) < (foltzAlphaHigh : ℝ) := by
    exact_mod_cast series_high
  constructor
  · calc
      (foltzAlphaLow : ℝ) < (tLow : ℝ) * (seriesPart : ℝ) := hL
      _ ≤ t * (seriesPart : ℝ) := mul_le_mul_of_nonneg_right htl.le hsNonneg
      _ ≤ foltzL / 2 := by simpa [foltzL, div_eq_mul_inv, mul_comm] using hrealLo
  · calc
      foltzL / 2 ≤ t * ((seriesPart : ℝ) + (seriesTail : ℝ)) := by
        simpa [foltzL, div_eq_mul_inv, mul_comm] using hrealHi
      _ ≤ (tHigh : ℝ) * ((seriesPart : ℝ) + (seriesTail : ℝ)) :=
        mul_le_mul_of_nonneg_right htu.le (add_nonneg hsNonneg htailNonneg)
      _ < (foltzAlphaHigh : ℝ) := hU
