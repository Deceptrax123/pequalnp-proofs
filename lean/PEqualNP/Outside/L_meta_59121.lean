import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59121 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181937 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
      ⟨.and, [1, 5]⟩,
      ⟨.or, [2, 3]⟩,
      ⟨.or, [0, 7]⟩,
      ⟨.or, [1, 7]⟩,
      ⟨.or, [2, 4]⟩,
      ⟨.and, [3, 10]⟩,
      ⟨.or, [5, 11]⟩,
      ⟨.or, [0, 12]⟩,
      ⟨.and, [9, 13]⟩,
      ⟨.not, [14]⟩,
      ⟨.and, [8, 15]⟩,
      ⟨.or, [6, 16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
