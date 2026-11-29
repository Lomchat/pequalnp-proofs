import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70535 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16227425 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
      ⟨.and, [0, 6]⟩,
      ⟨.or, [0, 1]⟩,
      ⟨.and, [7, 11]⟩,
      ⟨.or, [2, 11]⟩,
      ⟨.and, [8, 13]⟩,
      ⟨.or, [10, 12]⟩,
      ⟨.or, [14, 15]⟩,
      ⟨.or, [9, 16]⟩,
      ⟨.not, [17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
