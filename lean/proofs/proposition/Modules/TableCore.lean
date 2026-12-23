import Mathlib
import Target

structure FoltzRowState where
  index : ℕ
  value : ℕ
  step : ℕ
  deriving DecidableEq

def foltzAdvance (s : FoltzRowState) (c : Char) : FoltzRowState :=
  let step := s.step + (c.toNat - 48)
  ⟨s.index + 1, s.value + step, step⟩

def FoltzRowState.good (state : FoltzRowState) : Prop :=
  let q := (2 * state.index + 1) ^ 2
  let scale := 10 ^ 46
  let lo := 6584789484624083543125231736539842220134909857
  0 < state.value ∧ (state.value - 1) * scale ≤ lo * q ∧
    (lo + 1) * q < state.value * scale

instance (state : FoltzRowState) : Decidable state.good := by unfold FoltzRowState.good; infer_instance

def foltzChunkGood (chunk : String) (s t : FoltzRowState) : Bool :=
  (chunk.toList.scanl foltzAdvance s).all (fun state => decide state.good) &&
    decide (chunk.toList.foldl foltzAdvance s = t)

inductive FoltzScanCertified : List String → FoltzRowState → Prop
  | nil {s} : s.good → FoltzScanCertified [] s
  | cons {s t chunk chunks} :
      foltzChunkGood chunk s t = true → FoltzScanCertified chunks t →
        FoltzScanCertified (chunk :: chunks) s

theorem FoltzScanCertified.valid {chunks : List String} {s : FoltzRowState}
    (hc : FoltzScanCertified chunks s) (x : FoltzRowState)
    (hx : x ∈ (chunks.flatMap String.toList).scanl foltzAdvance s) : x.good := by
  induction hc with
  | nil hs =>
    simp only [List.flatMap_nil, List.scanl_nil, List.mem_singleton] at hx
    subst x
    exact hs
  | @cons s t chunk chunks hp hrest ih =>
    simp only [foltzChunkGood, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [List.flatMap_cons, List.scanl_append, hp.2, List.mem_append] at hx
    rcases hx with h | h
    · simpa using (List.all_eq_true.mp hp.1 x h)
    · exact ih (List.mem_of_mem_tail h)

theorem foltzIndex_fold (chars : List Char) (s : FoltzRowState) :
    (chars.foldl foltzAdvance s).index = s.index + chars.length := by
  induction chars generalizing s with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    simp [foltzAdvance]
    omega

private def foltzPairAdvance (s : ℕ × ℕ) (c : Char) : ℕ × ℕ :=
  let step := s.2 + (c.toNat - 48)
  (s.1 + step, step)

theorem foltzValue_fold (chars : List Char) (s : FoltzRowState) :
    ((chars.foldl foltzAdvance s).value, (chars.foldl foltzAdvance s).step) =
      chars.foldl foltzPairAdvance (s.value, s.step) := by
  induction chars generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    rfl

theorem foltzRow_eq_fold (n : ℕ) (hn : n ≠ 1) :
    foltzRow n =
      (((foltzDifferences.flatMap String.toList).take (n - 2)).foldl
        foltzAdvance ⟨2, 17, 11⟩).value := by
  simp only [foltzRow, hn, ↓reduceIte]
  exact (congrArg Prod.fst (foltzValue_fold
    ((foltzDifferences.flatMap String.toList).take (n - 2)) ⟨2, 17, 11⟩)).symm
