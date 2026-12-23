import TableSlice0
import TableSlice1
import TableSlice2
import TableSlice3
import TableSlice4

private inductive FoltzScanPath : List String → FoltzRowState → FoltzRowState → Prop
  | nil {s} : FoltzScanPath [] s s
  | cons {s t u chunk chunks} : foltzChunkGood chunk s t = true →
      FoltzScanPath chunks t u → FoltzScanPath (chunk :: chunks) s u

private theorem FoltzScanPath.fold {chunks : List String} {s t : FoltzRowState}
    (h : FoltzScanPath chunks s t) : (chunks.flatMap String.toList).foldl foltzAdvance s = t := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [foltzChunkGood, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.flatMap_cons, List.foldl_append, h.2, ih]

private theorem FoltzScanPath.certified {chunks : List String} {s t : FoltzRowState}
    (h : FoltzScanPath chunks s t) (ht : t.good) : FoltzScanCertified chunks s := by
  induction h with
  | nil => exact .nil ht
  | cons h _ ih => exact .cons h (ih ht)

private theorem certified_path : FoltzScanPath foltzDifferences ⟨2, 17, 11⟩ ⟨10000, 263417920, 52679⟩ := by
  apply FoltzScanPath.cons foltzSlice0
  apply FoltzScanPath.cons foltzSlice1
  apply FoltzScanPath.cons foltzSlice2
  apply FoltzScanPath.cons foltzSlice3
  apply FoltzScanPath.cons foltzSlice4
  apply FoltzScanPath.cons foltzSlice5
  apply FoltzScanPath.cons foltzSlice6
  apply FoltzScanPath.cons foltzSlice7
  apply FoltzScanPath.cons foltzSlice8
  apply FoltzScanPath.cons foltzSlice9
  apply FoltzScanPath.cons foltzSlice10
  apply FoltzScanPath.cons foltzSlice11
  apply FoltzScanPath.cons foltzSlice12
  apply FoltzScanPath.cons foltzSlice13
  apply FoltzScanPath.cons foltzSlice14
  apply FoltzScanPath.cons foltzSlice15
  apply FoltzScanPath.cons foltzSlice16
  apply FoltzScanPath.cons foltzSlice17
  apply FoltzScanPath.cons foltzSlice18
  apply FoltzScanPath.cons foltzSlice19
  apply FoltzScanPath.cons foltzSlice20
  apply FoltzScanPath.cons foltzSlice21
  apply FoltzScanPath.cons foltzSlice22
  apply FoltzScanPath.cons foltzSlice23
  apply FoltzScanPath.cons foltzSlice24
  apply FoltzScanPath.cons foltzSlice25
  apply FoltzScanPath.cons foltzSlice26
  apply FoltzScanPath.cons foltzSlice27
  apply FoltzScanPath.cons foltzSlice28
  apply FoltzScanPath.cons foltzSlice29
  apply FoltzScanPath.cons foltzSlice30
  apply FoltzScanPath.cons foltzSlice31
  apply FoltzScanPath.cons foltzSlice32
  apply FoltzScanPath.cons foltzSlice33
  apply FoltzScanPath.cons foltzSlice34
  apply FoltzScanPath.cons foltzSlice35
  apply FoltzScanPath.cons foltzSlice36
  apply FoltzScanPath.cons foltzSlice37
  apply FoltzScanPath.cons foltzSlice38
  apply FoltzScanPath.cons foltzSlice39
  apply FoltzScanPath.cons foltzSlice40
  apply FoltzScanPath.cons foltzSlice41
  apply FoltzScanPath.cons foltzSlice42
  apply FoltzScanPath.cons foltzSlice43
  apply FoltzScanPath.cons foltzSlice44
  apply FoltzScanPath.cons foltzSlice45
  apply FoltzScanPath.cons foltzSlice46
  apply FoltzScanPath.cons foltzSlice47
  apply FoltzScanPath.cons foltzSlice48
  apply FoltzScanPath.cons foltzSlice49
  exact FoltzScanPath.nil

private theorem certified_table : FoltzScanCertified foltzDifferences ⟨2, 17, 11⟩ :=
  certified_path.certified (by decide +kernel)

private theorem FoltzScanPath.length {chunks : List String} {s t : FoltzRowState}
    (hc : FoltzScanPath chunks s t) : (chunks.flatMap String.toList).length = t.index - s.index := by
  have hi := foltzIndex_fold (chunks.flatMap String.toList) s
  rw [hc.fold] at hi
  omega

private theorem differences_length : (foltzDifferences.flatMap String.toList).length = 9998 :=
  certified_path.length

theorem foltz_row_in_enclosure {n : ℕ} (hn : 0 < n) (hmax : n ≤ 10000) :
    0 < foltzRow n ∧
    (foltzRow n - 1) * 10 ^ 46 ≤ 6584789484624083543125231736539842220134909857 * (2 * n + 1) ^ 2 ∧
    6584789484624083543125231736539842220134909858 * (2 * n + 1) ^ 2 < foltzRow n * 10 ^ 46 := by
  by_cases h : n = 1
  · subst n
    decide +kernel
  · have hi : n - 2 < ((foltzDifferences.flatMap String.toList).scanl
        foltzAdvance ⟨2, 17, 11⟩).length := by
      rw [List.length_scanl, differences_length]
      omega
    have hchecked := certified_table.valid _ (List.getElem_mem hi)
    rw [List.getElem_scanl] at hchecked
    have he : (((foltzDifferences.flatMap String.toList).take (n - 2)).foldl
          foltzAdvance ⟨2, 17, 11⟩).index = n := by
      have hlen : ((foltzDifferences.flatMap String.toList).take (n - 2)).length = n - 2 := by
        rw [List.length_take, differences_length, Nat.min_eq_left (by omega)]
      have hadd : 2 + (n - 2) = n := by omega
      calc
        _ = 2 + ((foltzDifferences.flatMap String.toList).take (n - 2)).length :=
          foltzIndex_fold _ _
        _ = n := by rw [hlen, hadd]
    have hv := foltzRow_eq_fold n h
    simpa only [FoltzRowState.good, he, ← hv] using hchecked
