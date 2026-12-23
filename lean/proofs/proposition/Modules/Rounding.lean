import Mathlib
import Target

private theorem foltz_half_log_bounds {t : ℝ} (hpos : 0 < t) (hsmall : t ≤ 1 / 9) :
    t < 1 / 2 * Real.log ((1 + t) / (1 - t)) ∧
    1 / 2 * Real.log ((1 + t) / (1 - t)) < t + t ^ 3 / 2 := by
  have ht : t < 1 := by linarith
  have hlo := Real.sum_range_le_log_div hpos.le ht 2
  have hhi := Real.log_div_le_sum_range_add hpos.le ht 2
  norm_num [Finset.sum_range_succ] at hlo hhi
  have ht3 : 0 < t ^ 3 := pow_pos hpos _
  have hsq := pow_le_pow_left₀ hpos.le hsmall 2
  norm_num at hsq
  have hden : 0 < 1 - t ^ 2 := by linarith
  have htail : t ^ 5 / (1 - t ^ 2) < t ^ 3 / 6 := by
    apply (div_lt_iff₀ hden).mpr
    have h : t ^ 2 < (1 - t ^ 2) / 6 := by linarith
    calc
      t ^ 5 = t ^ 3 * t ^ 2 := by ring
      _ < t ^ 3 * ((1 - t ^ 2) / 6) := mul_lt_mul_of_pos_left h ht3
      _ = t ^ 3 / 6 * (1 - t ^ 2) := by ring
  constructor <;> linarith

private theorem foltz_half_log_constant :
    0 < foltzL / 2 ∧ foltzL / 2 < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hspos := Real.sqrt_nonneg (3 : ℝ)
  have hslt : Real.sqrt (3 : ℝ) < 2 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt (3 : ℝ) + 2 by positivity)]
  have hlo : 0 < foltzL := by
    apply Real.log_pos
    linarith
  have hhi : foltzL < Real.log 4 := by
    apply Real.log_lt_log
    · positivity
    · linarith
  have h4 : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num : (2 : ℝ) ≠ 1)]
  exact ⟨by linarith, by linarith⟩

theorem foltz_quadratic_gap (n : ℕ) (hn : 0 < n) :
    let B := foltzL * (2 * (n : ℝ) ^ 2 + 2 * n + 1 / 2)
    let A := foltzL / Real.log (1 + 1 / foltzU n)
    0 < B - A ∧ B - A < 1 / (2 * (2 * (n : ℝ) + 1) ^ 2) := by
  let u := foltzU n
  let v := (2 * (n : ℝ) + 1) ^ 2
  let t := 1 / v
  let a := foltzL / 2
  let h := 1 / 2 * Real.log ((1 + t) / (1 - t))
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 < u := by dsimp [u, foltzU]; positivity
  have hv : 9 ≤ v := by dsimp [v]; nlinarith
  have hvpos : 0 < v := by linarith
  have ht : 0 < t := one_div_pos.mpr hvpos
  have ht₁ : t ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hv
  have hvu : v = 2 * u + 1 := by dsimp [v, u, foltzU]; ring
  have hr : (1 + t) / (1 - t) = 1 + 1 / u := by
    have hden : 1 - t ≠ 0 := by linarith
    apply (div_eq_iff hden).mpr
    change 1 + 1 / v = (1 + 1 / u) * (1 - 1 / v)
    field_simp
    rw [hvu]
    ring
  have hb : foltzL * (2 * (n : ℝ) ^ 2 + 2 * n + 1 / 2) = a / t := by
    calc
      _ = foltzL / 2 * v := by dsimp [v]; ring
      _ = a / t := by
        apply (eq_div_iff ht.ne').mpr
        change foltzL / 2 * v * (1 / v) = foltzL / 2
        field_simp
  have ha : foltzL / Real.log (1 + 1 / foltzU n) = a / h := by
    dsimp [h, a]
    rw [hr]
    change foltzL / Real.log (1 + 1 / u) = (foltzL / 2) / (1 / 2 * Real.log (1 + 1 / u))
    ring
  have htarget : 1 / (2 * (2 * (n : ℝ) + 1) ^ 2) = t / 2 := by
    change 1 / (2 * v) = (1 / v) / 2
    field_simp
  dsimp only
  rw [hb, ha, htarget]
  obtain ⟨ha₀, ha₁⟩ := foltz_half_log_constant
  obtain ⟨hh₀, hh₁⟩ := foltz_half_log_bounds ht ht₁
  change t < h at hh₀
  change h < t + t ^ 3 / 2 at hh₁
  have hh : 0 < h := ht.trans hh₀
  refine ⟨sub_pos.mpr ((div_lt_div_iff_of_pos_left ha₀ hh ht).mpr hh₀), ?_⟩
  have hd : a / t - a / h = a * (h - t) / (t * h) := by
    field_simp
  rw [hd, div_lt_iff₀ (mul_pos ht hh)]
  have hfactor : a * (h - t) ≤ h - t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha₁.le (sub_nonneg.mpr hh₀.le)
  have hcube : t ^ 3 / 2 ≤ t / 2 * (t * h) := by
    calc
      t ^ 3 / 2 = (t * t / 2) * t := by ring
      _ ≤ (t * t / 2) * h := mul_le_mul_of_nonneg_left hh₀.le (by positivity)
      _ = t / 2 * (t * h) := by ring
  linarith

theorem foltz_floor_mismatch_approximation (n : ℕ) (hn : 0 < n)
    (hne : ⌊foltzL / Real.log (1 + 1 / foltzU n)⌋₊ ≠
      ⌊foltzL * (2 * (n : ℝ) ^ 2 + 2 * n + 1 / 2)⌋₊) :
    ∃ p : ℕ, let q := (2 * (n : ℝ) + 1) ^ 2
      0 ≤ foltzL / 2 - p / q ∧ foltzL / 2 - p / q < 1 / (2 * q ^ 2) := by
  let A := foltzL / Real.log (1 + 1 / foltzU n)
  let B := foltzL * (2 * (n : ℝ) ^ 2 + 2 * n + 1 / 2)
  let q := (2 * (n : ℝ) + 1) ^ 2
  have hpos : 0 < q := by dsimp [q]; positivity
  change ⌊A⌋₊ ≠ ⌊B⌋₊ at hne
  obtain ⟨hAB, hbound⟩ := foltz_quadratic_gap n hn
  change 0 < B - A at hAB
  change B - A < 1 / (2 * q) at hbound
  have hB : 0 ≤ B := by
    have hL : 0 < foltzL := by linarith [foltz_half_log_constant.1]
    dsimp [B]
    positivity
  let p := ⌊B⌋₊
  have hAp : A < (p : ℝ) :=
    Nat.lt_of_floor_lt (lt_of_le_of_ne (Nat.floor_mono (sub_nonneg.mp hAB.le)) hne)
  have hpB : (p : ℝ) ≤ B := Nat.floor_le hB
  have hBq : B = foltzL / 2 * q := by dsimp [B, q]; ring
  refine ⟨p, ?_, ?_⟩
  · change 0 ≤ foltzL / 2 - (p : ℝ) / q
    rw [sub_nonneg, div_le_iff₀ hpos, ← hBq]
    exact hpB
  · change foltzL / 2 - (p : ℝ) / q < 1 / (2 * q ^ 2)
    have hrewrite : foltzL / 2 - (p : ℝ) / q = (B - p) / q := by
      rw [sub_div, hBq, mul_div_cancel_right₀ _ hpos.ne']
    have hrewrite' : 1 / (2 * q ^ 2) = (1 / (2 * q)) / q := by
      field_simp
    rw [hrewrite, hrewrite']
    exact (div_lt_div_iff_of_pos_right hpos).mpr ((sub_lt_sub_left hAp B).trans hbound)
