import Mathlib
import Target
import Farey
import Rounding
import TableRows

private theorem foltzU_pos {n : ℕ} (hn : 0 < n) : 0 < foltzU n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold foltzU
  positivity

private theorem foltzL_pos : 0 < foltzL := by
  apply Real.log_pos
  linarith [Real.sqrt_nonneg (3 : ℝ)]

private theorem foltz_log_pos {n : ℕ} (hn : 0 < n) :
    0 < Real.log (1 + 1 / foltzU n) := by
  apply Real.log_pos
  have hu := foltzU_pos hn
  linarith [one_div_pos.mpr hu]

private theorem foltz_threshold {n : ℕ} (hn : 0 < n) (k : ℕ) :
    foltzC n k < 1 / 2 ↔ foltzX n ^ k < 2 - Real.sqrt 3 := by
  have hu := foltzU_pos hn
  have hx : 0 < foltzX n := by unfold foltzX; positivity
  have hx₁ : foltzX n ≤ 1 := by
    unfold foltzX
    apply (div_le_one (by positivity)).mpr
    linarith
  let y := foltzX n ^ k
  have hy : y ≤ 1 := pow_le_one₀ hx.le hx₁
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  -- The larger quadratic root lies above the whole range of y.
  have hfactor : y ^ 2 - 4 * y + 1 =
      (2 - Real.sqrt 3 - y) * (2 + Real.sqrt 3 - y) := by
    linear_combination hs
  have hplus : 0 < 2 + Real.sqrt 3 - y := by
    linarith [Real.sqrt_nonneg (3 : ℝ)]
  have hden : 0 < 1 + y ^ 2 := by positivity
  have hc : foltzC n k = 2 * y / (1 + y ^ 2) := by
    simp [foltzC, y, pow_mul, mul_comm 2 k]
  rw [hc, div_lt_iff₀ hden]
  calc
    2 * y < 1 / 2 * (1 + y ^ 2) ↔ 0 < y ^ 2 - 4 * y + 1 := by
      constructor <;> intro h <;> linarith
    _ ↔ y < 2 - Real.sqrt 3 := by
      rw [hfactor, mul_pos_iff_of_pos_right hplus, sub_pos]

private theorem foltz_log_bridge {n : ℕ} (hn : 0 < n) (k : ℕ) :
    foltzX n ^ k < 2 - Real.sqrt 3 ↔
      foltzL / Real.log (1 + 1 / foltzU n) < (k : ℝ) := by
  have hu := foltzU_pos hn
  have hd := foltz_log_pos hn
  have hx : 0 < foltzX n := by unfold foltzX; positivity
  have hbase : foltzX n = (1 + 1 / foltzU n)⁻¹ := by
    unfold foltzX
    have hu₁ : foltzU n + 1 ≠ 0 := by positivity
    have he : 1 + 1 / foltzU n = (foltzU n + 1) / foltzU n := by
      field_simp
    rw [he, inv_div]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hr₁ : 0 < 2 + Real.sqrt (3 : ℝ) := by positivity
  have hr : 2 - Real.sqrt (3 : ℝ) = (2 + Real.sqrt 3)⁻¹ := by
    rw [← one_div, eq_div_iff hr₁.ne']
    linear_combination -hs
  have hr₀ : 0 < 2 - Real.sqrt (3 : ℝ) := by rw [hr]; positivity
  have hp : Real.log (foltzX n ^ k) =
      -(k : ℝ) * Real.log (1 + 1 / foltzU n) := by
    rw [Real.log_pow, hbase, Real.log_inv]
    ring
  have hrlog : Real.log (2 - Real.sqrt (3 : ℝ)) = -foltzL := by
    rw [hr, Real.log_inv, foltzL]
  rw [← Real.log_lt_log_iff (pow_pos hx k) hr₀, hp, hrlog, div_lt_iff₀ hd]
  constructor <;> intro h <;> linarith

private noncomputable def exactRatio (n : ℕ) : ℝ := foltzL / Real.log (1 + 1 / foltzU n)

private noncomputable def approxRatio (n : ℕ) : ℝ := foltzL * (2 * (n : ℝ) ^ 2 + 2 * n + 1 / 2)

private def squareDen (n : ℕ) : ℕ := (2 * n + 1) ^ 2

private theorem approxRatio_eq (n : ℕ) : approxRatio n = foltzL / 2 * (squareDen n : ℝ) := by
  unfold approxRatio squareDen
  push_cast
  ring

private theorem foltzExact_least {n : ℕ} (hn : 0 < n) :
    foltzFirst n (⌊exactRatio n⌋₊ + 1) := by
  have hr : 0 ≤ exactRatio n := div_nonneg foltzL_pos.le (foltz_log_pos hn).le
  have hcross (k : ℕ) : foltzC n k < 1 / 2 ↔ exactRatio n < (k : ℝ) :=
    (foltz_threshold hn k).trans (foltz_log_bridge hn k)
  constructor
  · exact (hcross _).mpr (by simpa using Nat.lt_floor_add_one (exactRatio n))
  · intro k hk
    exact Nat.succ_le_of_lt ((Nat.floor_lt hr).mpr ((hcross k).mp hk))

private theorem foltz_finite_floors {n : ℕ} (hn : 0 < n) (hmax : n ≤ 100000000) :
    ⌊exactRatio n⌋₊ = ⌊approxRatio n⌋₊ := by
  by_contra h
  obtain ⟨p, hp₁, hp₂⟩ := foltz_floor_mismatch_approximation n hn h
  let q := squareDen n
  have hqLow : 9 ≤ q := by
    unfold q squareDen
    nlinarith
  have hqHigh : q ≤ 40000000400000001 := by
    change (2 * n + 1) ^ 2 ≤ (2 * 100000000 + 1 : ℕ) ^ 2
    gcongr
  have hqOdd : q % 2 = 1 := by
    have h : (2 * n + 1) % 2 = 1 := by omega
    change ((2 * n + 1) ^ 2) % 2 = 1
    rw [Nat.pow_mod, h]
  have hqSquare : Nat.sqrt q ^ 2 = q := by
    simp [q, squareDen, Nat.sqrt_eq']
  have hqCast : ((q : ℕ) : ℝ) = (2 * (n : ℝ) + 1) ^ 2 := by simp [q, squareDen]
  rw [← hqCast] at hp₁ hp₂
  have hsep := foltz_no_close_square_denominator hqLow hqHigh hqOdd hqSquare (sub_nonneg.mp hp₁)
  exact (not_lt_of_ge hsep) hp₂

private theorem table_floor {n : ℕ} (hn : 0 < n) (hmax : n ≤ 10000) :
    ⌊approxRatio n⌋₊ + 1 = foltzRow n := by
  obtain ⟨hk, hlow, hhigh⟩ := foltz_row_in_enclosure hn hmax
  let k := foltzRow n
  let q := squareDen n
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hD : (0 : ℝ) < 10 ^ 46 := by positivity
  have hb : 0 ≤ approxRatio n := by
    rw [approxRatio_eq]
    exact mul_nonneg (div_nonneg foltzL_pos.le (by norm_num)) hq
  have hLo :
      ((k - 1 : ℕ) : ℝ) * 10 ^ 46 ≤ 6584789484624083543125231736539842220134909857 * (q : ℝ) := by
    exact_mod_cast hlow
  have hHi :
      6584789484624083543125231736539842220134909858 * (q : ℝ) < (k : ℝ) * 10 ^ 46 := by
    exact_mod_cast hhigh
  have hLo' : ((k - 1 : ℕ) : ℝ) ≤ (foltzAlphaLow : ℝ) * q := by
    unfold foltzAlphaLow
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ hD]
    exact hLo
  have hHi' : (foltzAlphaHigh : ℝ) * q < (k : ℝ) := by
    unfold foltzAlphaHigh
    push_cast
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    exact hHi
  have hlo₁ : ((k - 1 : ℕ) : ℝ) ≤ approxRatio n :=
    hLo'.trans (by rw [approxRatio_eq]; exact mul_le_mul_of_nonneg_right foltz_alpha_enclosure.1.le hq)
  have hhi₁ : approxRatio n < (k : ℝ) :=
    (by rw [approxRatio_eq]; exact mul_le_mul_of_nonneg_right foltz_alpha_enclosure.2.le hq :
      approxRatio n ≤ (foltzAlphaHigh : ℝ) * q).trans_lt hHi'
  have hsucc : k - 1 + 1 = k := by omega
  have hFloor : ⌊approxRatio n⌋₊ = k - 1 := by
    apply (Nat.floor_eq_iff hb).mpr
    refine ⟨hlo₁, ?_⟩
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hsucc
    rwa [hcast]
  rw [hFloor, hsucc]

theorem wishpool_solution : wishpool_target_prop := by
  have hfinite (n : ℕ) (hn : 0 < n) (hmax : n ≤ 100000000) :
      foltzFirst n (⌊approxRatio n⌋₊ + 1) := by
    rw [← foltz_finite_floors hn hmax]
    exact foltzExact_least hn
  have htable (n : ℕ) (hn : 0 < n) (hmax : n ≤ 10000) :
      foltzFirst n (foltzRow n) := by
    rw [← table_floor hn hmax]
    exact hfinite n hn (hmax.trans (by decide))
  refine ⟨htable, hfinite, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [foltzX, foltzU]
  · norm_num [foltzC, foltzX, foltzU]
  · norm_num [foltzC, foltzX, foltzU]
  · norm_num [foltzC, foltzX, foltzU]
  · norm_num [foltzC, foltzX, foltzU]
  · exact htable 1 (by decide) (by decide)
