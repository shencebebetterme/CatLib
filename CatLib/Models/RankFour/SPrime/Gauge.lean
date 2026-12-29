/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:49:25 +08:00
-/
module

public import CatLib.Models.RankFour.InvolutionSymbols

/-! # Normalizing S′ trivalent bases

The involution and a vacuum channel determine thirteen vertex
rescalings. One effective gauge freedom is left. It will normalize
a nonzero entry of the three-channel block after the pentagon
equations have forced its nonvanishing.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.SPrime
open FSymbol
set_option maxHeartbeats 1400000

export FreeInvolution (Label Symbol toggle)
abbrev allows := FreeInvolution.allows true
abbrev Admissible := FreeInvolution.Admissible true
theorem unit_left : ∀ a b, allows 0 a b ↔ a = b := FreeInvolution.unit_left true
theorem unit_right : ∀ a b, allows a 0 b ↔ a = b := FreeInvolution.unit_right true
theorem toggle_left : ∀ a b, allows 1 a b ↔ a = toggle b := FreeInvolution.toggle_left true

theorem Admissible.vacuum_channel {F : Symbol} (h : Admissible F) : F 2 2 3 2 2 0 ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul (h.vacuum_path 3 2))

/-- The subscript on each pivot lists the three inputs, output and the
two intermediate labels of its recoupling coefficient, in that order. -/
structure Pivots (F : Symbol) : Prop where
  p112203 : F 1 1 2 2 0 3 = 1
  p122031 : F 1 2 2 0 3 1 = 1
  p122332 : F 1 2 2 3 3 2 = 1
  p221323 : F 2 2 1 3 2 3 = 1
  p123233 : F 1 2 3 2 3 3 = 1
  p212333 : F 2 1 2 3 3 3 = 1
  p121233 : F 1 2 1 2 3 3 = 1
  p212033 : F 2 1 2 0 3 3 = 1
  p123130 : F 1 2 3 1 3 0 = 1
  p223220 : F 2 2 3 2 2 0 = 1
  p123332 : F 1 2 3 3 3 2 = 1
  p212233 : F 2 1 2 2 3 3 = 1
  p122233 : F 1 2 2 2 3 3 = 1

/-- Unit-preserving normalization of trivalent bases. -/
theorem Admissible.normalize {F : Symbol} (h : Admissible F) :
    ∃ g : Label → Label → Label → ℂˣ, UnitalGauge 0 g ∧ Pivots (gauge g F) := by
  let w := FreeInvolution.entryUnit F
  let u132 := w 1 1 2 2 0 3
  let u320 := (w 1 2 2 0 3 1)⁻¹
  let u323 := (w 1 2 2 3 3 2)⁻¹
  let u233 := w 2 2 1 3 2 3
  let u332 := (u132⁻¹ * u233⁻¹ * w 1 2 3 2 3 3)⁻¹
  let u213 := (u233⁻¹ * u323 * w 2 1 2 3 3 3)⁻¹
  let u312 := (u132⁻¹ * u213⁻¹ * w 1 2 1 2 3 3)⁻¹
  let u230 := u213 * u320 * w 2 1 2 0 3 3
  let u331 := (u230⁻¹ * w 1 2 3 1 3 0)⁻¹
  let u232 := (u230⁻¹ * w 2 2 3 2 2 0)⁻¹
  let u333 := (u232⁻¹ * w 1 2 3 3 3 2)⁻¹
  let u322 := (u213 * u232⁻¹ * w 2 1 2 2 3 3)⁻¹
  let u223 := u132⁻¹ * u322 * w 1 2 2 2 3 3
  let g : Label → Label → Label → ℂˣ := fun a b c => match a,b,c with
    | 1,3,2 => u132
    | 2,1,3 => u213
    | 2,2,3 => u223
    | 2,3,0 => u230
    | 2,3,2 => u232
    | 2,3,3 => u233
    | 3,1,2 => u312
    | 3,2,0 => u320
    | 3,2,2 => u322
    | 3,2,3 => u323
    | 3,3,1 => u331
    | 3,3,2 => u332
    | 3,3,3 => u333
    | _,_,_ => 1
  refine ⟨g,fun s => ?_,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · fin_cases s <;> exact ⟨rfl,rfl⟩
  all_goals
    refine FreeInvolution.gauge_pivot F g ?_ ?_
    · first | exact Admissible.vacuum_channel h | (refine h.scalar _ _ _ _ _ _ ?_; decide)
    apply Additive.ofMul.injective
    dsimp only [g,w]
    simp only [u132,u320,u323,u233,u332,u213,u312,u230,u331,u232,u333,u322,u223,
      ofMul_mul,ofMul_inv,ofMul_one]
    abel

end CatLib.RankFour.SPrime
