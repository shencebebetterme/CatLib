/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:14:15 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Gauge
public import CatLib.Models.SlTwo.AdjointSix.Propagation

/-! # The one-dimensional blocks at level six

Each equation below is a pentagon with a single intermediate channel.
We first express these blocks through four entries. The two entries
involving the invertible label have squares one and the first entry,
respectively.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix

/-- Scalar blocks and their three auxiliary pivots. The indices on the
fields are the three inputs, output and the left and right internal labels. -/
structure ScalarBlocks (F : Symbol) : Prop where
  c321233 : F 3 2 1 2 3 3 = 1
  c132223 : F 1 3 2 2 2 3 = 1
  c133223 : F 1 3 3 2 2 3 = 1
  c132021 : F 1 3 2 0 2 1 = 1
  c312023 : F 3 1 2 0 2 3 = 1
  c312223 : F 3 1 2 2 2 3 = 1
  c322132 : F 3 2 2 1 3 2 = F 2 2 2 0 2 2
  c331232 : F 3 3 1 2 3 2 = F 2 3 1 3 2 2
  c232133 : F 2 3 2 1 3 3 = F 2 2 2 0 2 2
  c223123 : F 2 2 3 1 2 3 = F 2 2 2 0 2 2
  c323033 : F 3 2 3 0 3 3 = F 2 2 2 0 2 2
  c322023 : F 3 2 2 0 2 3 = F 2 2 2 1 3 3
  c332023 : F 3 3 2 0 2 3 = F 2 2 2 0 2 2
  c313222 : F 3 1 3 2 2 2 = F 2 1 3 3 3 2
  c311320 : F 3 1 1 3 2 0 = F 2 1 3 3 3 2
  c313122 : F 3 1 3 1 2 2 = F 2 1 3 3 3 2
  c313322 : F 3 1 3 3 2 2 = F 2 1 3 3 3 2
  c231232 : F 2 3 1 2 3 2 = 1
  c213232 : F 2 1 3 2 3 2 = 1
  c211230 : F 2 1 1 2 3 0 = 1
  c213032 : F 2 1 3 0 3 2 = 1
  c232022 : F 2 3 2 0 2 2 = F 2 2 2 1 3 3
  c332132 : F 3 3 2 1 3 2 = F 2 2 2 1 3 3
  c233032 : F 2 3 3 0 3 2 = F 2 2 2 0 2 2
  c133120 : F 1 3 3 1 2 0 = F 2 1 3 3 3 2
  c111100 : F 1 1 1 1 0 0 = F 2 1 3 3 3 2
  c113302 : F 1 1 3 3 0 2 = F 2 1 3 3 3 2
  c131322 : F 1 3 1 3 2 2 = F 2 1 3 3 3 2
  c132322 : F 1 3 2 3 2 2 = F 2 1 3 3 3 2
  c312323 : F 3 1 2 3 2 3 = F 2 1 3 3 3 2
  c133322 : F 1 3 3 3 2 2 = F 2 1 3 3 3 2
  c331322 : F 3 3 1 3 2 2 = F 2 1 3 3 3 2
  c321323 : F 3 2 1 3 2 3 = F 2 1 3 3 3 2 * F 2 3 1 3 2 2
  c221233 : F 2 2 1 2 3 3 = F 2 3 1 3 2 2
  c333122 : F 3 3 3 1 2 2 = F 2 1 3 3 3 2 * F 2 2 2 0 2 2
  c323122 : F 3 2 3 1 2 2 = F 2 1 3 3 3 2 * F 2 3 1 3 2 2 * F 2 2 2 1 3 3
  c233123 : F 2 3 3 1 2 3 = F 2 1 3 3 3 2 * F 2 3 1 3 2 2 * F 2 2 2 1 3 3
  c333033 : F 3 3 3 0 3 3 = F 2 1 3 3 3 2 * F 2 3 1 3 2 2 * F 2 2 2 1 3 3
  c223032 : F 2 2 3 0 3 2 = F 2 3 1 3 2 2 * F 2 2 2 1 3 3
  c322312 : F 3 2 2 3 1 2 = 1
  c223303 : F 2 2 3 3 0 3 = 1
  c232313 : F 2 3 2 3 1 3 = 1
  c221103 : F 2 2 1 1 0 3 = 1
  c321013 : F 3 2 1 0 1 3 = 1
  c231012 : F 2 3 1 0 1 2 = 1
  c331102 : F 3 3 1 1 0 2 = F 2 1 3 3 3 2
  square : (F 2 1 3 3 3 2)^2 = 1
  mixed : (F 2 3 1 3 2 2)^2 = F 2 1 3 3 3 2

set_option maxHeartbeats 1800000 in
theorem scalarBlocks {F : Symbol} (h : Admissible F) (p : Pivots F) : ScalarBlocks F := by
  have nz := h.scalar 2 1 3 3 3 2
  have e321233 : F 3 2 1 2 3 3 = 1 := by
    simpa [p.p123233,p.p122332,p.p121233,p.p221323] using h.path 1 2 2 1 2 3 3 3 3 2
  have e132223 : F 1 3 2 2 2 3 = 1 := by
    simpa [h.left 2 2 2,p.p112203,p.p122332] using (h.path 1 1 2 2 2 0 2 2 3 3).symm
  have e133223 : F 1 3 3 2 2 3 = 1 := by
    simpa [h.left 2 3 2,p.p112203,p.p123332] using (h.path 1 1 2 3 2 0 2 2 3 3).symm
  have e132021 : F 1 3 2 0 2 1 = 1 := by
    simpa [h.left 2 2 0,h.right 1 1 0,p.p112203,p.p122130] using (h.path 1 1 2 2 0 0 2 0 1 3).symm
  have e312023 : F 3 1 2 0 2 3 = 1 := by
    simpa [p.p123031,p.p121233,e132021,p.p212133] using h.path 1 2 1 2 0 3 2 3 1 3
  have e312223 : F 3 1 2 2 2 3 = 1 := by
    simpa [p.p123233,p.p121233,e132223,p.p212333] using h.path 1 2 1 2 2 3 2 3 3 3
  have e322132 : F 3 2 2 1 3 2 = F 2 2 2 0 2 2 := by
    simpa [p.p122130,p.p122332] using h.path 1 2 2 2 1 3 3 2 0 2
  have e331232 : F 3 3 1 2 3 2 = F 2 3 1 3 2 2 := by
    simpa [p.p122233,p.p123332,p.p121233] using h.path 1 2 3 1 2 3 3 2 3 2
  have e232133 : F 2 3 2 1 3 3 = F 2 2 2 0 2 2 := by
    simpa [e322132,p.p212133,p.p212333,p.p122332] using (h.path 2 1 2 2 1 3 3 2 3 3).symm
  have e223123 : F 2 2 3 1 2 3 = F 2 2 2 0 2 2 := by
    simpa [p.p212133,p.p221323,e232133,p.p212333] using h.path 2 2 1 2 1 2 3 3 3 3
  have e323033 : F 3 2 3 0 3 3 = F 2 2 2 0 2 2 := by
    simpa [p.p123031,p.p122332,e223123] using h.path 1 2 2 3 0 3 3 3 1 2
  have e322023 : F 3 2 2 0 2 3 = F 2 2 2 1 3 3 := by
    simpa [p.p123031,p.p122233,e132021] using h.path 1 2 2 2 0 3 2 3 1 3
  have e332023 : F 3 3 2 0 2 3 = F 2 2 2 0 2 2 := by
    simpa [p.p123031,p.p123233,e132021,e232133] using h.path 1 2 3 2 0 3 2 3 1 3
  have e313222 : F 3 1 3 2 2 2 = F 2 1 3 3 3 2 := by
    simpa [p.p122233,p.p121233,e133223] using h.path 1 2 1 3 2 3 2 2 3 3
  have e311320 : F 3 1 1 3 2 0 = F 2 1 3 3 3 2 := by
    simpa [p.p212233,e313222,h.mid 3 2 2,p.p112203] using (h.path 3 1 1 2 2 2 3 3 2 0).symm
  have e313122 : F 3 1 3 1 2 2 = F 2 1 3 3 3 2 := by
    simpa [p.p212133,e311320,h.mid 3 2 1,p.p112203] using h.path 3 1 1 2 1 2 3 3 2 0
  have e313322 : F 3 1 3 3 2 2 = F 2 1 3 3 3 2 := by
    simpa [p.p212333,e311320,h.mid 3 2 3,p.p112203] using h.path 3 1 1 2 3 2 3 3 2 0
  have e231232 : F 2 3 1 2 3 2 = 1 := by
    have u : F 2 3 1 2 3 2 * F 2 1 3 3 3 2 = F 2 1 3 3 3 2 := by
      simpa [e311320,h.right 2 3 3,p.p221323] using (h.path 2 3 1 1 3 3 2 0 3 2).symm
    exact mul_right_cancel₀ nz (u.trans (one_mul _).symm)
  have e213232 : F 2 1 3 2 3 2 = 1 := by
    simpa [e321233,p.p212333,e231232,p.p121233] using h.path 2 1 2 1 2 3 3 3 2 3
  have e211230 : F 2 1 1 2 3 0 = 1 := by
    simpa [e312223,e213232,h.mid 2 2 2,p.p112203] using (h.path 2 1 1 2 2 3 2 3 2 0).symm
  have e213032 : F 2 1 3 0 3 2 = 1 := by
    simpa [e312023,e211230,h.mid 2 2 0,p.p112203] using h.path 2 1 1 2 0 3 2 3 2 0
  have e232022 : F 2 3 2 0 2 2 = F 2 2 2 1 3 3 := by
    simpa [e322023,e213032,p.p212233,p.p122233] using (h.path 2 1 2 2 0 3 2 3 2 3).symm
  have e332132 : F 3 3 2 1 3 2 = F 2 2 2 1 3 3 := by
    simpa [p.p122130,p.p123332,e232022] using h.path 1 2 3 2 1 3 3 2 0 2
  have e233032 : F 2 3 3 0 3 2 = F 2 2 2 0 2 2 := by
    simpa [e323033,e213032,p.p212333,p.p123233] using (h.path 2 1 2 3 0 3 3 3 2 3).symm
  have e133120 : F 1 3 3 1 2 0 = F 2 1 3 3 3 2 := by
    simpa [e313122,p.p122130,p.p121233,e213032] using (h.path 1 2 1 3 1 3 2 2 0 3).symm
  have e111100 : F 1 1 1 1 0 0 = F 2 1 3 3 3 2 := by
    simpa [h.left 2 3 1,p.p112203,e133120,p.p123031] using h.path 1 1 2 3 1 0 2 1 0 3
  have square : (F 2 1 3 3 3 2)^2 = 1 := by
    simpa [h.left 1 1 0,h.right 1 1 0,e111100,h.mid 1 1 0,pow_two] using (h.path 1 1 1 1 0 0 1 0 1 0).symm
  have e113302 : F 1 1 3 3 0 2 = F 2 1 3 3 3 2 := by
    simpa [h.left 1 2 3,e111100,h.mid 1 2 3,p.p112203] using h.path 1 1 1 2 3 0 1 3 2 0
  have e131322 : F 1 3 1 3 2 2 = F 2 1 3 3 3 2 := by
    simpa [h.left 2 1 3,e113302,p.p112203,p.p121233] using (h.path 1 1 2 1 3 0 2 3 2 3).symm
  have e132322 : F 1 3 2 3 2 2 = F 2 1 3 3 3 2 := by
    simpa [h.left 2 2 3,e113302,p.p112203,p.p122233] using (h.path 1 1 2 2 3 0 2 3 2 3).symm
  have e312323 : F 3 1 2 3 2 3 = F 2 1 3 3 3 2 := by
    simpa [p.p123332,p.p121233,e132322,p.p212233] using h.path 1 2 1 2 3 3 2 3 2 3
  have e133322 : F 1 3 3 3 2 2 = F 2 1 3 3 3 2 := by
    simpa [h.left 2 3 3,e113302,p.p112203,p.p123233] using (h.path 1 1 2 3 3 0 2 3 2 3).symm
  have e331322 : F 3 3 1 3 2 2 = F 2 1 3 3 3 2 := by
    simpa [p.p122332,p.p123233,e131322,e231232] using h.path 1 2 3 1 3 3 2 2 2 3
  have e321323 : F 3 2 1 3 2 3 = F 2 1 3 3 3 2 * F 2 3 1 3 2 2 := by
    have u : F 3 2 1 3 2 3 * F 2 1 3 3 3 2 = F 2 3 1 3 2 2 := by
      simpa [p.p212233,p.p121233] using h.path 2 1 2 1 3 3 2 3 2 3
    rw [← u,← mul_assoc,mul_comm (F 2 1 3 3 3 2),mul_assoc,← sq,square,mul_one]
  have e221233 : F 2 2 1 2 3 3 = F 2 3 1 3 2 2 := by
    apply mul_left_cancel₀ nz
    simpa [e321323,p.p123332,p.p122233,e131322,mul_assoc] using (h.path 1 2 2 1 3 3 2 3 2 3).symm
  have e333122 : F 3 3 3 1 2 2 = F 2 1 3 3 3 2 * F 2 2 2 0 2 2 := by
    simpa [p.p122130,p.p123233,e133120,e233032] using h.path 1 2 3 3 1 3 2 2 0 3
  have e323122 : F 3 2 3 1 2 2 = F 2 1 3 3 3 2 * F 2 3 1 3 2 2 * F 2 2 2 1 3 3 := by
    simpa [p.p212133,e321323,e332132,p.p212233] using h.path 3 2 1 2 1 2 3 3 2 3
  have e233123 : F 2 3 3 1 2 3 = F 2 1 3 3 3 2 * F 2 3 1 3 2 2 * F 2 2 2 1 3 3 := by
    simpa [e323122,p.p212133,p.p212233,p.p123332] using (h.path 2 1 2 3 1 3 2 2 3 3).symm
  have e333033 : F 3 3 3 0 3 3 = F 2 1 3 3 3 2 * F 2 3 1 3 2 2 * F 2 2 2 1 3 3 := by
    simpa [p.p123031,p.p123332,e233123] using h.path 1 2 3 3 0 3 3 3 1 2
  have e223032 : F 2 2 3 0 3 2 = F 2 3 1 3 2 2 * F 2 2 2 1 3 3 := by
    apply mul_left_cancel₀ nz
    simpa [e323122,p.p122130,p.p122233,e133120,mul_assoc] using (h.path 1 2 2 3 1 3 2 2 0 3).symm
  have e322312 : F 3 2 2 3 1 2 = 1 := by
    simpa [p.p122332,p.p122130,h.mid 1 2 3,p.p222202] using h.path 1 2 2 2 3 3 1 2 2 0
  have e223303 : F 2 2 3 3 0 3 = 1 := by
    simpa [h.left 2 1 3,p.p222202,p.p221323] using h.path 2 2 2 1 3 0 2 3 3 2
  have e232313 : F 2 3 2 3 1 3 = 1 := by
    simpa [e322312,p.p212333,p.p212133,p.p122332] using (h.path 2 1 2 2 3 3 1 2 3 3).symm
  have e221103 : F 2 2 1 1 0 3 = 1 := by
    simpa [h.left 1 2 3,e223303,e232313,p.p212333] using (h.path 2 2 1 2 3 0 1 3 3 3).symm
  have e321013 : F 3 2 1 0 1 3 = 1 := by
    simpa [p.p123031,p.p122130,h.mid 1 1 0,e221103] using h.path 1 2 2 1 0 3 1 3 1 0
  have e231012 : F 2 3 1 0 1 2 = 1 := by
    simpa [e321013,e213032,p.p212133,p.p121233] using (h.path 2 1 2 1 0 3 1 3 2 3).symm
  have e331102 : F 3 3 1 1 0 2 = F 2 1 3 3 3 2 := by
    simpa [p.p122130,p.p123031,e111100,e231012] using h.path 1 2 3 1 1 3 0 2 0 1
  have mixed : (F 2 3 1 3 2 2)^2 = F 2 1 3 3 3 2 := by
    have u : (F 2 3 1 3 2 2)^2 * F 2 1 3 3 3 2 = 1 := by
      simpa [e211230,h.right 2 3 2,e221233,e311320,pow_two] using (h.path 2 3 1 1 2 2 3 0 3 2).symm
    exact mul_right_cancel₀ nz (u.trans ((pow_two _).symm.trans square).symm)
  exact ⟨e321233,e132223,e133223,e132021,e312023,e312223,e322132,e331232,e232133,
    e223123,e323033,e322023,e332023,e313222,e311320,e313122,e313322,e231232,
    e213232,e211230,e213032,e232022,e332132,e233032,e133120,e111100,e113302,
    e131322,e132322,e312323,e133322,e331322,e321323,e221233,e333122,e323122,
    e233123,e333033,e223032,e322312,e223303,e232313,e221103,e321013,e231012,
    e331102,square,mixed⟩

end CatLib.RankFour.AdjointSix
