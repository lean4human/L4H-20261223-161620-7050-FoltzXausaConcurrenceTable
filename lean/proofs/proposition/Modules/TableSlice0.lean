import TableCore

theorem foltzSlice0 :
    foltzChunkGood (foltzDifferences[0]?.getD "") ⟨2, 17, 11⟩ ⟨202, 108008, 1065⟩ = true := by
  decide +kernel

theorem foltzSlice1 :
    foltzChunkGood (foltzDifferences[1]?.getD "") ⟨202, 108008, 1065⟩ ⟨402, 426711, 2117⟩ = true := by
  decide +kernel

theorem foltzSlice2 :
    foltzChunkGood (foltzDifferences[2]?.getD "") ⟨402, 426711, 2117⟩ ⟨602, 956128, 3171⟩ = true := by
  decide +kernel

theorem foltzSlice3 :
    foltzChunkGood (foltzDifferences[3]?.getD "") ⟨602, 956128, 3171⟩ ⟨802, 1696259, 4225⟩ = true := by
  decide +kernel

theorem foltzSlice4 :
    foltzChunkGood (foltzDifferences[4]?.getD "") ⟨802, 1696259, 4225⟩ ⟨1002, 2647102, 5278⟩ = true := by
  decide +kernel

theorem foltzSlice5 :
    foltzChunkGood (foltzDifferences[5]?.getD "") ⟨1002, 2647102, 5278⟩ ⟨1202, 3808659, 6332⟩ = true := by
  decide +kernel

theorem foltzSlice6 :
    foltzChunkGood (foltzDifferences[6]?.getD "") ⟨1202, 3808659, 6332⟩ ⟨1402, 5180929, 7385⟩ = true := by
  decide +kernel

theorem foltzSlice7 :
    foltzChunkGood (foltzDifferences[7]?.getD "") ⟨1402, 5180929, 7385⟩ ⟨1602, 6763913, 8439⟩ = true := by
  decide +kernel

theorem foltzSlice8 :
    foltzChunkGood (foltzDifferences[8]?.getD "") ⟨1602, 6763913, 8439⟩ ⟨1802, 8557609, 9492⟩ = true := by
  decide +kernel

theorem foltzSlice9 :
    foltzChunkGood (foltzDifferences[9]?.getD "") ⟨1802, 8557609, 9492⟩ ⟨2002, 10562019, 10546⟩ = true := by
  decide +kernel
