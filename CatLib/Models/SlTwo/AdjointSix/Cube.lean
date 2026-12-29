/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:18:29 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.ScalarBlocks

/-! # The cube of the generating object at level six

We retain the one-channel blocks `T,R`, the three-channel block
`[[X,1,1],[L,U,V],[M,W,J]]` and the two-channel block `[[D,E],[H,Z]]`.
Every displayed relation is a pentagon on four copies of the generator.
The indices denote the four inputs, the output and both internal paths.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix

/-- Scalar equations on the four recoupling blocks. -/
structure Equations (A B T R X L U V M W J D E H Z : ℂ) : Prop where
  square : A^2 = 1
  mixed : B^2 = A
  vacuum : X ≠ 0
  p222220220 : X = L * T
  p222222020 : L = T * X * T
  p222230231 : X = A * M * R
  p222233131 : M = A * B * (R * X * R)
  p222200202 : 1 = X * X + T * L + R * M
  p222222032 : E = T * V
  p222222033 : D = T * E
  p222222023 : V = T * D
  p222233123 : Z = R * H
  p222232331 : Z * L = E * L * R
  p222220223 : 1 = V * D + H * H
  p222220233 : 0 = V * E + H * Z
  p222200232 : 0 = X + T * V + R * J
  p222230232 : A = X + D * V + J * J
  p222233132 : J * A = A * B * (R * A * J)
  p222233122 : H = R * A * W
  p222200222 : 0 = X + T * U + R * W

set_option maxHeartbeats 1600000 in
theorem equations {F : Symbol} (h : Admissible F) (p : Pivots F) :
    Equations (F 2 1 3 3 3 2) (F 2 3 1 3 2 2) (F 2 2 2 0 2 2) (F 2 2 2 1 3 3) (F 2 2 2 2 0 0)
    (F 2 2 2 2 2 0) (F 2 2 2 2 2 2) (F 2 2 2 2 2 3) (F 2 2 2 2 3 0) (F 2 2 2 2 3 2)
    (F 2 2 2 2 3 3) (F 2 2 2 3 2 2) (F 2 2 2 3 2 3) (F 2 2 2 3 3 2) (F 2 2 2 3 3 3) := by
  have s := scalarBlocks h p
  have nz := h.scalar 2 3 1 3 2 2
  have v322222 : F 3 2 2 2 2 2 = F 2 2 2 3 3 2 := by
    simpa [p.p122233,s.c132223] using h.path 1 2 2 2 2 3 2 2 3 3
  have v322310 : F 3 2 2 3 1 0 = F 2 2 2 2 0 0 := by
    simpa [h.right 1 2 3,p.p122130,h.mid 1 2 3] using h.path 1 2 2 2 3 3 1 0 2 0
  have v322313 : F 3 2 2 3 1 3 = 1 := by
    simpa [p.p123332,p.p122130,h.mid 1 2 3,p.p222203] using h.path 1 2 2 2 3 3 1 3 2 0
  have v322320 : F 3 2 2 3 2 0 = F 2 1 3 3 3 2 * F 2 2 2 2 3 0 := by
    simpa [h.right 1 2 3,p.p122233,s.c132322] using h.path 1 2 2 2 3 3 2 0 2 3
  have v322323 : F 3 2 2 3 2 3 = F 2 1 3 3 3 2 * F 2 2 2 2 3 3 := by
    simpa [p.p123332,p.p122233,s.c132322] using h.path 1 2 2 2 3 3 2 3 2 3
  have v322330 : F 3 2 2 3 3 0 = F 2 2 2 2 2 0 := by
    simpa [h.right 1 2 3,p.p122332] using h.path 1 2 2 2 3 3 3 0 2 2
  have v223222 : F 2 2 3 2 2 2 = F 2 2 2 3 2 3 := by
    apply mul_left_cancel₀ nz
    simpa [s.c221233,s.c231232,mul_comm] using h.path 2 2 2 1 2 2 3 3 2 3
  have v223223 : F 2 2 3 2 2 3 = F 2 2 2 3 2 2 := by
    apply mul_left_cancel₀ nz
    simpa [s.c221233,p.p221323,mul_comm] using h.path 2 2 2 1 2 2 3 3 3 2
  have v223301 : F 2 2 3 3 0 1 = F 2 2 2 2 0 0 := by
    simpa [h.left 2 1 3,h.mid 2 1 3,s.c221103] using h.path 2 2 2 1 3 0 2 3 1 0
  have v223302 : F 2 2 3 3 0 2 = F 2 1 3 3 3 2 := by
    simpa [h.left 2 1 3,p.p222203,s.c221233,← sq,s.mixed] using h.path 2 2 2 1 3 0 2 3 2 3
  have v223321 : F 2 2 3 3 2 1 = F 2 2 2 2 2 0 := by
    simpa [p.p221323,h.mid 2 1 3,s.c221103] using h.path 2 2 2 1 3 2 2 3 1 0
  have v223331 : F 2 2 2 2 3 0 = F 2 1 3 3 3 2 * F 2 3 1 3 2 2 * F 2 2 3 3 3 1 := by
    simpa [s.c321323,h.mid 2 1 3,s.c221103] using (h.path 2 2 2 1 3 3 2 3 1 0).symm
  have v223332 : F 2 2 2 2 3 3 * F 2 1 3 3 3 2 = F 2 1 3 3 3 2 * F 2 3 1 3 2 2 * F 2 2 3 3 3 2 := by
    simpa [s.c321323,s.c221233,mul_assoc,← sq,s.mixed] using (h.path 2 2 2 1 3 3 2 3 2 3).symm
  have v232223 : F 2 3 2 2 2 3 = F 2 2 2 3 3 2 := by
    simpa [v322222,p.p212233,p.p122332] using (h.path 2 1 2 2 2 3 2 2 3 3).symm
  have v232311 : F 2 3 2 3 1 1 = F 2 2 2 2 0 0 := by
    simpa [v322310,h.right 2 1 3,p.p212133,p.p122130] using (h.path 2 1 2 2 3 3 1 0 1 3).symm
  have v232312 : F 2 3 2 3 1 2 = F 2 1 3 3 3 2 := by
    simpa [v322313,p.p212133,p.p122233] using (h.path 2 1 2 2 3 3 1 3 2 3).symm
  have v232321 : F 2 3 2 3 2 1 = F 2 1 3 3 3 2 * F 2 2 2 2 3 0 := by
    simpa [v322320,h.right 2 1 3,p.p212233,p.p122130] using (h.path 2 1 2 2 3 3 2 0 1 3).symm
  have v232322 : F 2 3 2 3 2 2 = F 2 2 2 2 3 3 := by
    have q : F 2 3 2 3 2 2 = F 2 1 3 3 3 2 * F 2 2 2 2 3 3 * F 2 1 3 3 3 2 := by
      simpa [v322323,p.p212233,p.p122233] using (h.path 2 1 2 2 3 3 2 3 2 3).symm
    rw [q,mul_right_comm,← sq,s.square,one_mul]
  have v232331 : F 2 3 2 3 3 1 = F 2 2 2 2 2 0 := by
    simpa [v322330,h.right 2 1 3,p.p212333,p.p122130] using (h.path 2 1 2 2 3 3 3 0 1 3).symm
  refine ⟨s.square,s.mixed,h.vacuum,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [h.left 2 2 2,p.p222202] using h.path 2 2 2 2 2 0 2 2 0 2
  · simpa [p.p222202] using h.path 2 2 2 2 2 2 0 2 0 2
  · simpa [h.left 2 2 3,v223301,p.p222203,v232321] using h.path 2 2 2 2 3 0 2 3 1 3
  · have q := h.path 2 2 2 2 3 3 1 3 1 3
    simp [v322313,v232311] at q
    simpa [q] using v223331
  · simpa [Fin.sum_univ_four,h.left 2 2 0,h.right 2 2 0,h.mid 2 2 0,h.off 2 2 2 2 0 1,p.p222202,p.p222203,s.c232022] using h.pent 2 2 2 2 0 0 2 0 2
  · simpa [p.p222203,v223222,p.p222202] using h.path 2 2 2 2 2 2 0 3 2 2
  · simpa [p.p222203,v223223] using h.path 2 2 2 2 2 2 0 3 3 2
  · simpa [p.p222202,p.p222203] using h.path 2 2 2 2 2 2 0 2 3 2
  · simpa [s.c322312,s.c232313] using h.path 2 2 2 2 3 3 1 2 3 3
  · simpa [v223321,v232331] using h.path 2 2 2 2 3 2 3 3 1 3
  · simpa [Fin.sum_univ_four,h.left 2 2 2,p.p222203,h.off 2 0 2 2 2 3,h.off 2 2 2 2 0 1,p.p222202,v232223] using h.pent 2 2 2 2 2 0 2 2 3
  · simpa [Fin.sum_univ_four,h.off 0 2 2 2 2 3,h.off 2 0 2 2 2 3,h.off 2 2 2 2 0 1,p.p222202,p.p222203,v232223] using h.pent 2 2 2 2 2 0 2 3 3
  · simpa [Fin.sum_univ_four,h.off 0 2 2 0 2 3,h.mid 2 2 0,p.p222203,h.off 2 2 2 2 0 1,p.p222202,s.c232022] using h.pent 2 2 2 2 0 0 2 3 2
  · simpa [Fin.sum_univ_four,h.left 2 2 3,v223302,h.mid 2 2 3,p.p222203,h.off 2 2 2 2 0 1,p.p222202,v232322] using h.pent 2 2 2 2 3 0 2 3 2
  · have q := h.path 2 2 2 2 3 3 1 3 2 3
    simp [v322313,v232312] at q
    simpa [q] using v223332
  · simpa [s.c322312,v232312] using h.path 2 2 2 2 3 3 1 2 2 3
  · simpa [Fin.sum_univ_four,h.off 0 2 2 0 2 2,h.mid 2 2 0,p.p222202,h.off 2 2 2 2 0 1,p.p222203,s.c232022] using h.pent 2 2 2 2 0 0 2 2 2

end CatLib.RankFour.AdjointSix
