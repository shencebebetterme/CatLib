/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:58:20 +08:00
-/
module

public import CatLib.Models.RankFour.SPrime.ScalarBlocks

/-! # Reduction of the two- and three-channel S′ blocks

Knowing the cube and the scalar blocks suffices by the free involution.
Here we recover the cube, together with the entries needed for the
remaining pentagons, from eleven coefficients. In all equations used
in this step the long path has just one contributing channel.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.SPrime

/-- The invertible part restricts its mixed coefficient to a fourth root. -/
theorem ScalarBlocks.fourth {F : Symbol} (s : ScalarBlocks F) : F 2 2 1 0 1 3 ^ 4 = 1 := by
  change F 2 2 1 0 1 3 ^ (2 * 2) = _
  rw [pow_mul, s.mixed, s.square]

structure MatrixEntries (F : Symbol) : Prop where
  c233232 : F 2 3 3 2 3 2 = F 2 2 1 0 1 3 ^ 2 * F 3 3 3 3 2 2
  c233233 : F 2 3 3 2 3 3 = F 2 2 1 0 1 3 ^ 2 * F 3 3 3 3 2 3
  c223322 : F 2 2 3 3 2 2 = F 2 2 1 0 1 3 ^ 2 * F 3 3 3 3 2 3
  c223210 : F 2 2 3 2 1 0 = F 2 2 1 0 1 3 * F 2 3 2 2 0 0
  c232323 : F 2 3 2 3 2 3 = F 2 2 1 0 1 3 * F 2 3 3 2 2 2
  c233301 : F 2 3 3 3 0 1 = F 2 2 1 0 1 3 ^ 3 * F 2 3 2 2 0 0
  c322322 : F 3 2 2 3 2 2 = F 2 2 1 0 1 3 * F 2 3 3 2 2 2
  c222222 : F 2 2 2 2 2 2 = F 2 2 1 0 1 3 ^ 2 * F 3 3 3 3 2 2
  c223323 : F 2 2 3 3 2 3 = F 2 2 1 0 1 3 ^ 2 * F 3 3 3 3 2 2
  c222232 : F 2 2 2 2 3 2 = F 2 2 1 0 1 3 ^ 3 * F 2 3 3 2 2 2
  c222223 : F 2 2 2 2 2 3 = F 3 3 3 3 2 3
  c223223 : F 2 2 3 2 2 3 = F 3 3 2 1 2 3 * F 3 3 3 3 2 2
  c232233 : F 2 3 2 2 3 3 = F 3 3 2 1 2 3 * F 3 3 3 3 2 2
  c223333 : F 2 2 3 3 3 3 = F 2 3 3 2 2 2
  c222321 : F 2 2 2 3 2 1 = 1
  c222323 : F 2 2 2 3 2 3 = F 2 2 1 0 1 3 ^ 2 * F 3 3 2 3 2 2
  c222233 : F 2 2 2 2 3 3 = F 3 2 2 1 2 3 * F 3 3 2 3 2 2
  c222313 : F 2 2 2 3 1 3 = F 2 2 1 0 1 3 * F 2 3 3 3 0 3
  c223212 : F 2 2 3 2 1 2 = F 2 2 1 0 1 3 ^ 2 * F 2 3 3 3 0 3
  c222331 : F 2 2 2 3 3 1 = F 2 2 1 0 1 3 * F 2 3 3 3 2 1
  c223230 : F 2 2 3 2 3 0 = F 2 2 1 0 1 3 ^ 2 * F 2 3 3 3 2 1
  c222333 : F 2 2 2 3 3 3 = F 2 2 1 0 1 3 * F 2 3 3 3 2 3
  c222311 : F 2 2 2 3 1 1 = F 2 3 2 2 0 0
  c223222 : F 2 2 3 2 2 2 = F 2 2 1 0 1 3 ^ 2 * F 3 3 2 3 2 2
  c222322 : F 2 2 2 3 2 2 = F 3 3 2 1 2 3 * F 3 3 3 3 2 2
  c223233 : F 2 2 3 2 3 3 = F 3 3 2 1 2 3 ^ 2 * F 2 3 3 3 2 1 * F 3 3 3 3 2 2
  c222332 : F 2 2 2 3 3 2 = F 2 2 1 0 1 3 ^ 3 * F 3 3 2 1 2 3 ^ 2 * F 2 3 3 3 2 1 * F 3 3 3 3 2 2
  c223332 : F 2 2 3 3 3 2 = F 2 2 1 0 1 3 ^ 3 * F 3 2 2 1 2 3 * F 3 3 2 3 2 2
  c333333 : F 3 3 3 3 3 3 = F 2 2 1 0 1 3 ^ 3 * F 3 2 2 1 2 3 * F 3 3 2 3 2 2
  c223213 : F 2 2 3 2 1 3 = F 2 2 1 0 1 3 * F 2 3 2 2 0 0 * F 3 3 2 1 2 3 ^ 2
  c222312 : F 2 2 2 3 1 2 = F 2 3 2 2 0 0 * F 3 3 2 1 2 3 ^ 2

set_option maxHeartbeats 2700000 in
theorem matrixEntries {F : Symbol} (h : Admissible F) (p : Pivots F)
    (s : ScalarBlocks F) : MatrixEntries F := by
  have fourth := s.fourth
  have e233232 : F 2 3 3 2 3 2 = F 2 2 1 0 1 3 ^ 2 * F 3 3 3 3 2 2 := by
    simpa [s.c132223,s.c133322,p.p123233,← s.mixed] using h.path 1 3 3 3 2 2 3 2 3 2
  have e233233 : F 2 3 3 2 3 3 = F 2 2 1 0 1 3 ^ 2 * F 3 3 3 3 2 3 := by
    simpa [s.c133223,s.c133322,p.p123233,← s.mixed] using h.path 1 3 3 3 2 2 3 3 3 2
  have e223322 : F 2 2 3 3 2 2 = F 2 2 1 0 1 3 ^ 2 * F 3 3 3 3 2 3 := by
    have eq := (h.path 2 1 3 3 3 3 2 3 2 2).symm
    simp only [s.c213332,s.c213232,s.c133223,← s.mixed] at eq
    linear_combination eq
  have e223210 : F 2 2 3 2 1 0 = F 2 2 1 0 1 3 * F 2 3 2 2 0 0 := by
    simpa [p.p112203,p.p212033] using h.path 2 2 1 2 2 1 0 3 0 3
  have e232323 : F 2 3 2 3 2 3 = F 2 2 1 0 1 3 * F 2 3 3 2 2 2 := by
    simpa [s.c221233,s.c231232,s.c321233] using (h.path 2 3 2 1 2 2 3 3 2 3).symm
  have e233301 : F 2 3 3 3 0 1 = F 2 2 1 0 1 3 ^ 3 * F 2 3 2 2 0 0 := by
    have eq := h.path 2 3 2 1 3 0 2 3 1 0
    simp only [h.left 2 1 3,h.mid 2 1 3,s.c321103,← s.mixed] at eq
    linear_combination eq
  have e322322 : F 3 2 2 3 2 2 = F 2 2 1 0 1 3 * F 2 3 3 2 2 2 := by
    simpa [p.p212333,p.p212233,e232323,p.p122332] using h.path 2 1 2 2 3 3 2 2 3 3
  have e222222 : F 2 2 2 2 2 2 = F 2 2 1 0 1 3 ^ 2 * F 3 3 3 3 2 2 := by
    simpa [s.c213232,p.p221323,e233232] using h.path 2 2 1 3 2 2 3 2 2 3
  have e223323 : F 2 2 3 3 2 3 = F 2 2 1 0 1 3 ^ 2 * F 3 3 3 3 2 2 := by
    simpa [p.p221323,e222222] using h.path 2 2 2 1 3 2 2 3 3 2
  have e222232 : F 2 2 2 2 3 2 = F 2 2 1 0 1 3 ^ 3 * F 2 3 3 2 2 2 := by
    have eq := h.path 1 3 2 2 2 2 3 2 3 2
    simp only [s.c132223,s.c132322,p.p122233,e322322,← s.mixed] at eq
    linear_combination eq
  have e222223 : F 2 2 2 2 2 3 = F 3 3 3 3 2 3 := by
    have eq := h.path 2 2 1 3 2 2 3 2 3 3
    simp only [s.c213232,p.p221323,e233233,s.c213332,← s.mixed] at eq
    linear_combination eq + F 3 3 3 3 2 3 * fourth
  have e223223 : F 2 2 3 2 2 3 = F 3 3 2 1 2 3 * F 3 3 3 3 2 2 := by
    have eq := h.path 2 2 2 3 2 2 2 3 0 2
    simp only [p.p223220,e222222,s.c223023,← s.mixed] at eq
    linear_combination eq + F 3 3 2 1 2 3 * F 3 3 3 3 2 2 * fourth
  have e232233 : F 2 3 2 2 3 3 = F 3 3 2 1 2 3 * F 3 3 3 3 2 2 := by
    simpa [p.p212233,e223223,p.p221323,p.p212333] using (h.path 2 2 1 2 2 2 3 3 3 3).symm
  have e223333 : F 2 2 3 3 3 3 = F 2 3 3 2 2 2 := by
    have eq := (h.path 2 2 3 1 2 3 3 2 2 3).symm
    simp only [s.c331232,e222232,s.c231232] at eq
    linear_combination eq + F 2 3 3 2 2 2 * fourth
  have e222321 : F 2 2 2 3 2 1 = 1 := by
    have eq := h.path 2 2 1 3 3 2 3 2 1 3
    simp only [s.c213332,p.p221323,s.c233331,← s.mixed] at eq
    linear_combination F 2 2 1 0 1 3 ^ 2 * eq + fourth - F 2 2 2 3 2 1 * fourth
  have e222323 : F 2 2 2 3 2 3 = F 2 2 1 0 1 3 ^ 2 * F 3 3 2 3 2 2 := by
    have eq := (h.path 2 1 3 2 3 3 2 2 3 2).symm
    simp only [p.p212333,s.c213232,s.c132322,← s.mixed] at eq
    linear_combination F 2 2 1 0 1 3 ^ 2 * eq - F 2 2 2 3 2 3 * fourth
  have e222233 : F 2 2 2 2 3 3 = F 3 2 2 1 2 3 * F 3 3 2 3 2 2 := by
    have eq := h.path 2 2 2 2 2 2 3 3 0 3
    simp only [p.p223220,e222323,s.c232230,s.c222033,← s.mixed] at eq
    linear_combination eq + F 3 2 2 1 2 3 * F 3 3 2 3 2 2 * fourth
  have e222313 : F 2 2 2 3 1 3 = F 2 2 1 0 1 3 * F 2 3 3 3 0 3 := by
    have eq := (h.path 2 3 1 2 3 0 1 3 3 2).symm
    simp only [h.left 1 2 3,s.c231102,s.c312323,← s.mixed] at eq
    linear_combination F 2 2 1 0 1 3 * eq - F 2 2 2 3 1 3 * fourth
  have e223212 : F 2 2 3 2 1 2 = F 2 2 1 0 1 3 ^ 2 * F 2 3 3 3 0 3 := by
    have eq := h.path 2 2 2 1 2 1 3 3 2 3
    simp only [p.p121233,e222313,s.c231232,s.c221233] at eq
    linear_combination eq
  have e222331 : F 2 2 2 3 3 1 = F 2 2 1 0 1 3 * F 2 3 3 3 2 1 := by
    have eq := (h.path 2 3 1 2 3 2 3 3 1 2).symm
    simp only [p.p212333,s.c231322,s.c312123,← s.mixed] at eq
    linear_combination F 2 2 1 0 1 3 * eq - F 2 2 2 3 3 1 * fourth
  have e223230 : F 2 2 3 2 3 0 = F 2 2 1 0 1 3 ^ 2 * F 2 3 3 3 2 1 := by
    have eq := h.path 2 2 2 1 2 3 3 3 0 1
    simp only [s.c321233,e222331,s.c211230] at eq
    linear_combination eq
  have e222333 : F 2 2 2 3 3 3 = F 2 2 1 0 1 3 * F 2 3 3 3 2 3 := by
    have eq := (h.path 2 3 1 2 3 2 3 3 3 2).symm
    simp only [p.p212333,s.c231322,s.c312323,← s.mixed] at eq
    linear_combination F 2 2 1 0 1 3 * eq - F 2 2 2 3 3 3 * fourth
  have e222311 : F 2 2 2 3 1 1 = F 2 3 2 2 0 0 := by
    have eq := (h.path 2 2 2 1 2 1 3 3 0 1).symm
    simp only [p.p121233,e223210,s.c211230] at eq
    linear_combination F 2 2 1 0 1 3 ^ 3 * eq + F 2 3 2 2 0 0 * fourth - F 2 2 2 3 1 1 * fourth
  have e223222 : F 2 2 3 2 2 2 = F 2 2 1 0 1 3 ^ 2 * F 3 3 2 3 2 2 := by
    have eq := h.path 2 2 2 1 2 2 3 3 2 3
    simp only [s.c221233,e222323,s.c231232] at eq
    linear_combination F 2 2 1 0 1 3 ^ 3 * eq + F 2 2 1 0 1 3 ^ 2 * F 3 3 2 3 2 2 * fourth - F 2 2 3 2 2 2 * fourth
  have e222322 : F 2 2 2 3 2 2 = F 3 3 2 1 2 3 * F 3 3 3 3 2 2 := by
    have eq := (h.path 2 2 2 1 2 2 3 3 3 2).symm
    simp only [s.c221233,e223223,p.p221323] at eq
    linear_combination F 2 2 1 0 1 3 ^ 3 * eq + F 3 3 2 1 2 3 * F 3 3 3 3 2 2 * fourth - F 2 2 2 3 2 2 * fourth
  have e223233 : F 2 2 3 2 3 3 = F 3 3 2 1 2 3 ^ 2 * F 2 3 3 3 2 1 * F 3 3 3 3 2 2 := by
    have eq := h.path 2 2 2 3 2 2 3 3 0 2
    simp only [p.p223220,e222322,e223230,s.c223023,← s.mixed] at eq
    linear_combination eq + F 3 3 2 1 2 3 ^ 2 * F 2 3 3 3 2 1 * F 3 3 3 3 2 2 * fourth
  have e222332 : F 2 2 2 3 3 2 = F 2 2 1 0 1 3 ^ 3 * F 3 3 2 1 2 3 ^ 2 * F 2 3 3 3 2 1 * F 3 3 3 3 2 2 := by
    have eq := (h.path 2 2 2 1 2 3 3 3 3 2).symm
    simp only [s.c321233,e223233,s.c221233,p.p221323] at eq
    linear_combination F 2 2 1 0 1 3 ^ 3 * eq - F 2 2 2 3 3 2 * fourth
  have e223332 : F 2 2 3 3 3 2 = F 2 2 1 0 1 3 ^ 3 * F 3 2 2 1 2 3 * F 3 3 2 3 2 2 := by
    have eq := h.path 2 2 2 1 3 3 2 3 2 3
    simp only [s.c321323,e222233,s.c231322,s.c221233,← s.mixed] at eq
    linear_combination F 2 2 1 0 1 3 * eq - F 2 2 3 3 3 2 * fourth
  have e333333 : F 3 3 3 3 3 3 = F 2 2 1 0 1 3 ^ 3 * F 3 2 2 1 2 3 * F 3 3 2 3 2 2 := by
    have eq := h.path 2 1 3 3 3 3 3 3 2 2
    simp only [s.c213332,e223332,s.c133223,← s.mixed] at eq
    linear_combination F 2 2 1 0 1 3 ^ 2 * eq + F 2 2 1 0 1 3 ^ 3 * F 3 2 2 1 2 3 * F 3 3 2 3 2 2 * fourth - F 3 3 3 3 3 3 * fourth
  have e223213 : F 2 2 3 2 1 3 = F 2 2 1 0 1 3 * F 2 3 2 2 0 0 * F 3 3 2 1 2 3 ^ 2 := by
    have eq := h.path 2 2 2 3 2 2 1 3 0 2
    simp only [p.p223220,s.c222122,e223210,s.c223023,← s.mixed] at eq
    linear_combination eq + F 2 2 1 0 1 3 * F 2 3 2 2 0 0 * F 3 3 2 1 2 3 ^ 2 * fourth
  have e222312 : F 2 2 2 3 1 2 = F 2 3 2 2 0 0 * F 3 3 2 1 2 3 ^ 2 := by
    have eq := (h.path 2 2 2 1 2 1 3 3 3 2).symm
    simp only [p.p121233,e223213,s.c221233,p.p221323] at eq
    linear_combination F 2 2 1 0 1 3 ^ 3 * eq + F 2 3 2 2 0 0 * F 3 3 2 1 2 3 ^ 2 * fourth - F 2 2 2 3 1 2 * fourth
  exact ⟨e233232,e233233,e223322,e223210,e232323,e233301,e322322,e222222,
    e223323,e222232,e222223,e223223,e232233,e223333,e222321,e222323,
    e222233,e222313,e223212,e222331,e223230,e222333,e222311,e223222,
    e222322,e223233,e222332,e223332,e333333,e223213,e222312⟩

end CatLib.RankFour.SPrime
