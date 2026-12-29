/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:56:47 +08:00
-/
module

public import CatLib.Models.RankFour.SPrime.Gauge

/-! # The scalar blocks of S′

Pentagons with a single admissible intermediate label express all
one-dimensional blocks through four scalars. The pentagons with the
invertible object also determine three entries in larger blocks.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.SPrime

/-- Subscripts list the three input objects, the output and the
intermediate labels on the left and on the right. -/
structure ScalarBlocks (F : Symbol) : Prop where
  c321233 : F 3 2 1 2 3 3 = 1
  c132223 : F 1 3 2 2 2 3 = 1
  c133223 : F 1 3 3 2 2 3 = 1
  c133021 : F 1 3 3 0 2 1 = 1
  c312223 : F 3 1 2 2 2 3 = 1
  c313022 : F 3 1 3 0 2 2 = F 2 1 3 1 3 2
  c311320 : F 3 1 1 3 2 0 = F 2 1 3 1 3 2
  c313222 : F 3 1 3 2 2 2 = F 2 1 3 1 3 2
  c313322 : F 3 1 3 3 2 2 = F 2 1 3 1 3 2
  c231232 : F 2 3 1 2 3 2 = 1
  c213232 : F 2 1 3 2 3 2 = 1
  c211230 : F 2 1 1 2 3 0 = 1
  c213332 : F 2 1 3 3 3 2 = F 2 1 3 1 3 2
  c133322 : F 1 3 3 3 2 2 = F 2 1 3 1 3 2
  c113302 : F 1 1 3 3 0 2 = F 2 1 3 1 3 2
  c131322 : F 1 3 1 3 2 2 = F 2 1 3 1 3 2
  c132322 : F 1 3 2 3 2 2 = F 2 1 3 1 3 2
  c312323 : F 3 1 2 3 2 3 = F 2 1 3 1 3 2
  c111100 : F 1 1 1 1 0 0 = F 2 1 3 1 3 2
  c132120 : F 1 3 2 1 2 0 = F 2 1 3 1 3 2
  c312123 : F 3 1 2 1 2 3 = F 2 1 3 1 3 2
  c321103 : F 3 2 1 1 0 3 = F 2 1 3 1 3 2 * F 2 2 1 0 1 3
  c231102 : F 2 3 1 1 0 2 = F 2 2 1 0 1 3
  c331012 : F 3 3 1 0 1 2 = F 2 2 1 0 1 3
  c323330 : F 3 2 3 3 3 0 = 1
  c233331 : F 2 3 3 3 3 1 = 1
  c232230 : F 2 3 2 2 3 0 = 1
  c321323 : F 3 2 1 3 2 3 = F 2 1 3 1 3 2 * F 2 2 1 0 1 3
  c221233 : F 2 2 1 2 3 3 = F 2 2 1 0 1 3
  c231322 : F 2 3 1 3 2 2 = F 2 2 1 0 1 3
  c331232 : F 3 3 1 2 3 2 = F 2 2 1 0 1 3
  c331322 : F 3 3 1 3 2 2 = F 2 1 3 1 3 2
  c222033 : F 2 2 2 0 3 3 = F 2 1 3 1 3 2 * F 3 2 2 1 2 3
  c232033 : F 2 3 2 0 3 3 = F 2 1 3 1 3 2 * F 3 3 2 1 2 3
  c322032 : F 3 2 2 0 3 2 = F 2 1 3 1 3 2 * F 3 3 2 1 2 3
  c222122 : F 2 2 2 1 2 2 = F 2 1 3 1 3 2 * F 3 3 2 1 2 3
  c223023 : F 2 2 3 0 2 3 = F 2 1 3 1 3 2 * F 3 3 2 1 2 3
  c323133 : F 3 2 3 1 3 3 = F 2 1 3 1 3 2 * F 3 3 2 1 2 3
  c233132 : F 2 3 3 1 3 2 = F 3 3 2 1 2 3
  c333022 : F 3 3 3 0 2 2 = F 3 3 2 1 2 3
  c232122 : F 2 3 2 1 2 2 = F 2 1 3 1 3 2 * F 3 2 2 1 2 3
  c332032 : F 3 3 2 0 3 2 = F 2 1 3 1 3 2 * F 3 2 2 1 2 3
  c323022 : F 3 2 3 0 2 2 = F 2 2 1 0 1 3 * F 3 2 2 1 2 3
  c233023 : F 2 3 3 0 2 3 = F 2 2 1 0 1 3 * F 3 2 2 1 2 3
  c333133 : F 3 3 3 1 3 3 = F 2 2 1 0 1 3 * F 3 2 2 1 2 3
  c223132 : F 2 2 3 1 3 2 = F 2 2 1 0 1 3 * F 3 2 2 1 2 3
  square : (F 2 1 3 1 3 2)^2 = 1
  mixed : (F 2 2 1 0 1 3)^2 = F 2 1 3 1 3 2

set_option maxHeartbeats 1800000 in
theorem scalarBlocks {F : Symbol} (h : Admissible F) (p : Pivots F) : ScalarBlocks F := by
  have nz := h.scalar 2 1 3 1 3 2
  have e321233 : F 3 2 1 2 3 3 = 1 := by
    simpa [p.p123233,p.p122332,p.p121233,p.p221323] using h.path 1 2 2 1 2 3 3 3 3 2
  have e132223 : F 1 3 2 2 2 3 = 1 := by
    simpa [h.left 2 2 2,p.p112203,p.p122332] using (h.path 1 1 2 2 2 0 2 2 3 3).symm
  have e133223 : F 1 3 3 2 2 3 = 1 := by
    simpa [h.left 2 3 2,p.p112203,p.p123332] using (h.path 1 1 2 3 2 0 2 2 3 3).symm
  have e133021 : F 1 3 3 0 2 1 = 1 := by
    simpa [h.left 2 3 0,h.right 1 1 0,p.p112203,p.p123130] using (h.path 1 1 2 3 0 0 2 0 1 3).symm
  have e312223 : F 3 1 2 2 2 3 = 1 := by
    simpa [p.p123233,p.p121233,e132223,p.p212333] using h.path 1 2 1 2 2 3 2 3 3 3
  have e313022 : F 3 1 3 0 2 2 = F 2 1 3 1 3 2 := by
    simpa [p.p122031,p.p121233,e133021] using h.path 1 2 1 3 0 3 2 2 1 3
  have e311320 : F 3 1 1 3 2 0 = F 2 1 3 1 3 2 := by
    simpa [p.p212033,e313022,h.mid 3 2 0,p.p112203] using (h.path 3 1 1 2 0 2 3 3 2 0).symm
  have e313222 : F 3 1 3 2 2 2 = F 2 1 3 1 3 2 := by
    simpa [p.p212233,e311320,h.mid 3 2 2,p.p112203] using h.path 3 1 1 2 2 2 3 3 2 0
  have e313322 : F 3 1 3 3 2 2 = F 2 1 3 1 3 2 := by
    simpa [p.p212333,e311320,h.mid 3 2 3,p.p112203] using h.path 3 1 1 2 3 2 3 3 2 0
  have e231232 : F 2 3 1 2 3 2 = 1 := by
    have u : F 2 3 1 2 3 2 * F 2 1 3 1 3 2 = F 2 1 3 1 3 2 := by
      simpa [e311320,h.right 2 3 3,p.p221323] using (h.path 2 3 1 1 3 3 2 0 3 2).symm
    exact mul_right_cancel₀ nz (u.trans (one_mul _).symm)
  have e213232 : F 2 1 3 2 3 2 = 1 := by
    simpa [e321233,p.p212333,e231232,p.p121233] using h.path 2 1 2 1 2 3 3 3 2 3
  have e211230 : F 2 1 1 2 3 0 = 1 := by
    simpa [e312223,e213232,h.mid 2 2 2,p.p112203] using (h.path 2 1 1 2 2 3 2 3 2 0).symm
  have e213332 : F 2 1 3 3 3 2 = F 2 1 3 1 3 2 := by
    simpa [e313222,p.p122233,p.p121233,e133223] using (h.path 1 2 1 3 2 3 2 2 3 3).symm
  have e133322 : F 1 3 3 3 2 2 = F 2 1 3 1 3 2 := by
    simpa [e313322,p.p122332,p.p121233,e213232] using (h.path 1 2 1 3 3 3 2 2 2 3).symm
  have e113302 : F 1 1 3 3 0 2 = F 2 1 3 1 3 2 := by
    simpa [h.left 2 3 3,p.p112203,e133322,p.p123233] using h.path 1 1 2 3 3 0 2 3 2 3
  have e131322 : F 1 3 1 3 2 2 = F 2 1 3 1 3 2 := by
    simpa [h.left 2 1 3,e113302,p.p112203,p.p121233] using (h.path 1 1 2 1 3 0 2 3 2 3).symm
  have e132322 : F 1 3 2 3 2 2 = F 2 1 3 1 3 2 := by
    simpa [h.left 2 2 3,e113302,p.p112203,p.p122233] using (h.path 1 1 2 2 3 0 2 3 2 3).symm
  have e312323 : F 3 1 2 3 2 3 = F 2 1 3 1 3 2 := by
    simpa [p.p123332,p.p121233,e132322,p.p212233] using h.path 1 2 1 2 3 3 2 3 2 3
  have e111100 : F 1 1 1 1 0 0 = F 2 1 3 1 3 2 := by
    simpa [h.left 1 2 3,e113302,h.mid 1 2 3,p.p112203] using (h.path 1 1 1 2 3 0 1 3 2 0).symm
  have square : (F 2 1 3 1 3 2)^2 = 1 := by
    simpa [h.left 1 1 0,h.right 1 1 0,e111100,h.mid 1 1 0,pow_two] using (h.path 1 1 1 1 0 0 1 0 1 0).symm
  have cancel (x : ℂ) : F 2 1 3 1 3 2 * (F 2 1 3 1 3 2 * x) = x := by
    rw [← mul_assoc,← sq,square,one_mul]
  have e132120 : F 1 3 2 1 2 0 = F 2 1 3 1 3 2 := by
    simpa [h.left 2 2 1,e111100,p.p112203,p.p122031] using (h.path 1 1 2 2 1 0 2 1 0 3).symm
  have e312123 : F 3 1 2 1 2 3 = F 2 1 3 1 3 2 := by
    simpa [p.p123130,p.p121233,e132120,p.p212033] using h.path 1 2 1 2 1 3 2 3 0 3
  have e321103 : F 3 2 1 1 0 3 = F 2 1 3 1 3 2 * F 2 2 1 0 1 3 := by
    simpa [p.p123130,p.p122031,e111100] using h.path 1 2 2 1 1 3 0 3 0 1
  have e231102 : F 2 3 1 1 0 2 = F 2 2 1 0 1 3 := by
    simpa [e321103,p.p212033,p.p121233,mul_comm,mul_assoc,mul_left_comm,cancel] using (h.path 2 1 2 1 1 3 0 3 2 3).symm
  have e331012 : F 3 3 1 0 1 2 = F 2 2 1 0 1 3 := by
    simpa [p.p122031,p.p123130,h.mid 1 1 0,e231102] using h.path 1 2 3 1 0 3 1 2 1 0
  have e323330 : F 3 2 3 3 3 0 = 1 := by
    simpa [h.right 1 2 3,p.p122332,p.p123332,p.p223220] using h.path 1 2 2 3 3 3 3 0 2 2
  have e233331 : F 2 3 3 3 3 1 = 1 := by
    simpa [e323330,h.right 2 1 3,p.p212333,p.p123130] using (h.path 2 1 2 3 3 3 3 0 1 3).symm
  have e232230 : F 2 3 2 2 3 0 = 1 := by
    simpa [p.p212233,p.p223220,p.p221323,p.p212033] using (h.path 2 2 1 2 2 2 3 3 0 3).symm
  have e321323 : F 3 2 1 3 2 3 = F 2 1 3 1 3 2 * F 2 2 1 0 1 3 := by
    simpa [e233331,e232230,h.mid 2 1 3,e321103] using h.path 2 3 2 1 3 3 2 3 1 0
  have e221233 : F 2 2 1 2 3 3 = F 2 2 1 0 1 3 := by
    simpa [e133223,e132322,p.p121233,e321323,mul_assoc,cancel] using h.path 1 3 2 1 2 2 3 3 3 2
  have e231322 : F 2 3 1 3 2 2 = F 2 2 1 0 1 3 := by
    simpa [e321323,e213332,p.p212233,p.p121233,mul_comm,mul_assoc,mul_left_comm,cancel] using (h.path 2 1 2 1 3 3 2 3 2 3).symm
  have e331232 : F 3 3 1 2 3 2 = F 2 2 1 0 1 3 := by
    simpa [p.p122233,p.p123332,p.p121233,e231322] using h.path 1 2 3 1 2 3 3 2 3 2
  have e331322 : F 3 3 1 3 2 2 = F 2 1 3 1 3 2 := by
    simpa [p.p122332,p.p123233,e131322,e231232] using h.path 1 2 3 1 3 3 2 2 2 3
  have e222033 : F 2 2 2 0 3 3 = F 2 1 3 1 3 2 * F 3 2 2 1 2 3 := by
    apply mul_left_cancel₀ nz
    simpa [p.p123130,p.p122233,e132120,cancel] using (h.path 1 2 2 2 1 3 2 3 0 3).symm
  have e232033 : F 2 3 2 0 3 3 = F 2 1 3 1 3 2 * F 3 3 2 1 2 3 := by
    apply mul_left_cancel₀ nz
    simpa [p.p123130,p.p123233,e132120,cancel] using (h.path 1 2 3 2 1 3 2 3 0 3).symm
  have e322032 : F 3 2 2 0 3 2 = F 2 1 3 1 3 2 * F 3 3 2 1 2 3 := by
    simpa [p.p212033,p.p212333,e232033,p.p122332] using h.path 2 1 2 2 0 3 3 2 3 3
  have e222122 : F 2 2 2 1 2 2 = F 2 1 3 1 3 2 * F 3 3 2 1 2 3 := by
    simpa [e322032,p.p122031,p.p122332] using (h.path 1 2 2 2 0 3 3 2 1 2).symm
  have e223023 : F 2 2 3 0 2 3 = F 2 1 3 1 3 2 * F 3 3 2 1 2 3 := by
    simpa [p.p212033,p.p221323,e232033,p.p212333] using h.path 2 2 1 2 0 2 3 3 3 3
  have e323133 : F 3 2 3 1 3 3 = F 2 1 3 1 3 2 * F 3 3 2 1 2 3 := by
    simpa [p.p123130,p.p122332,e223023] using h.path 1 2 2 3 1 3 3 3 0 2
  have e233132 : F 2 3 3 1 3 2 = F 3 3 2 1 2 3 := by
    simpa [e323133,p.p212333,p.p123233,mul_comm,mul_assoc,mul_left_comm,cancel] using (h.path 2 1 2 3 1 3 3 3 2 3).symm
  have e333022 : F 3 3 3 0 2 2 = F 3 3 2 1 2 3 := by
    simpa [p.p122031,p.p123233,e133021,e233132] using h.path 1 2 3 3 0 3 2 2 1 3
  have e232122 : F 2 3 2 1 2 2 = F 2 1 3 1 3 2 * F 3 2 2 1 2 3 := by
    simpa [p.p212233,p.p122233,mul_comm] using (h.path 2 1 2 2 1 3 2 3 2 3).symm
  have e332032 : F 3 3 2 0 3 2 = F 2 1 3 1 3 2 * F 3 2 2 1 2 3 := by
    simpa [p.p122031,p.p123332,e232122] using h.path 1 2 3 2 0 3 3 2 1 2
  have e323022 : F 3 2 3 0 2 2 = F 2 2 1 0 1 3 * F 3 2 2 1 2 3 := by
    simpa [p.p212033,e321323,e332032,p.p212233,mul_assoc,mul_left_comm,cancel] using h.path 3 2 1 2 0 2 3 3 2 3
  have e233023 : F 2 3 3 0 2 3 = F 2 2 1 0 1 3 * F 3 2 2 1 2 3 := by
    simpa [e323022,p.p212033,p.p212233,p.p123332] using (h.path 2 1 2 3 0 3 2 2 3 3).symm
  have e333133 : F 3 3 3 1 3 3 = F 2 2 1 0 1 3 * F 3 2 2 1 2 3 := by
    simpa [p.p123130,p.p123332,e233023] using h.path 1 2 3 3 1 3 3 3 0 2
  have e223132 : F 2 2 3 1 3 2 = F 2 2 1 0 1 3 * F 3 2 2 1 2 3 := by
    simpa [e323022,p.p122031,p.p122233,e133021] using (h.path 1 2 2 3 0 3 2 2 1 3).symm
  have mixed : (F 2 2 1 0 1 3)^2 = F 2 1 3 1 3 2 := by
    simpa [e111100,h.right 2 2 1,e231102,e211230,pow_two] using (h.path 2 2 1 1 1 1 0 0 2 3).symm
  exact ⟨e321233,e132223,e133223,e133021,e312223,e313022,e311320,e313222,
    e313322,e231232,e213232,e211230,e213332,e133322,e113302,e131322,
    e132322,e312323,e111100,e132120,e312123,e321103,e231102,e331012,
    e323330,e233331,e232230,e321323,e221233,e231322,e331232,e331322,
    e222033,e232033,e322032,e222122,e223023,e323133,e233132,e333022,
    e232122,e332032,e323022,e233023,e333133,e223132,square,mixed⟩

end CatLib.RankFour.SPrime
