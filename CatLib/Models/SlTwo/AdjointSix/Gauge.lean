/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:08:03 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Channels

/-! # A unital gauge for the level-six even rule

There are seventeen nonunit vertex scalars. Three are free after the
object rescalings. We successively prescribe the other fourteen using
twelve one-dimensional blocks and two entries in the vacuum row.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix
open FSymbol
set_option maxHeartbeats 1400000

/-- The subscript on each pivot lists the three inputs, output and the
two intermediate labels of its recoupling coefficient, in that order. -/
structure Pivots (F : Symbol) : Prop where
  p122332 : F 1 2 2 3 3 2 = 1
  p221323 : F 2 2 1 3 2 3 = 1
  p212333 : F 2 1 2 3 3 3 = 1
  p222202 : F 2 2 2 2 0 2 = 1
  p122130 : F 1 2 2 1 3 0 = 1
  p212133 : F 2 1 2 1 3 3 = 1
  p222203 : F 2 2 2 2 0 3 = 1
  p123332 : F 1 2 3 3 3 2 = 1
  p212233 : F 2 1 2 2 3 3 = 1
  p122233 : F 1 2 2 2 3 3 = 1
  p112203 : F 1 1 2 2 0 3 = 1
  p121233 : F 1 2 1 2 3 3 = 1
  p123031 : F 1 2 3 0 3 1 = 1
  p123233 : F 1 2 3 2 3 3 = 1

/-- Unit-preserving normalization of trivalent bases. -/
theorem Admissible.normalize {F : Symbol} (h : Admissible F) :
    ∃ g : Label → Label → Label → ℂˣ, UnitalGauge 0 g ∧ Pivots (gauge g F) := by
  let w (a b c d x y : Label) : ℂˣ :=
    if t : F a b c d x y ≠ 0 then Units.mk0 _ t else 1
  let u323 := (w 1 2 2 3 3 2)⁻¹
  let u233 := w 2 2 1 3 2 3
  let u213 := (u233⁻¹ * u323 * w 2 1 2 3 3 3)⁻¹
  let u220 := (w 2 2 2 2 0 2)⁻¹
  let u321 := (u220⁻¹ * w 1 2 2 1 3 0)⁻¹
  let u231 := u213 * u321 * w 2 1 2 1 3 3
  let u232 := u220 * w 2 2 2 2 0 3
  let u333 := (u232⁻¹ * w 1 2 3 3 3 2)⁻¹
  let u322 := (u213 * u232⁻¹ * w 2 1 2 2 3 3)⁻¹
  let u132 := u322 * w 1 2 2 2 3 3
  let u110 := (u132⁻¹ * w 1 1 2 2 0 3)⁻¹
  let u312 := (u132⁻¹ * u213⁻¹ * w 1 2 1 2 3 3)⁻¹
  let u330 := (u110⁻¹ * u231⁻¹ * w 1 2 3 0 3 1)⁻¹
  let u332 := (u132⁻¹ * u233⁻¹ * w 1 2 3 2 3 3)⁻¹
  let g : Label → Label → Label → ℂˣ := fun a b c => match a,b,c with
    | 1,1,0 => u110
    | 1,3,2 => u132
    | 2,1,3 => u213
    | 2,2,0 => u220
    | 2,3,1 => u231
    | 2,3,2 => u232
    | 2,3,3 => u233
    | 3,1,2 => u312
    | 3,2,1 => u321
    | 3,2,2 => u322
    | 3,2,3 => u323
    | 3,3,0 => u330
    | 3,3,2 => u332
    | 3,3,3 => u333
    | _,_,_ => 1
  have pivot {a b c d x y : Label} (nz : F a b c d x y ≠ 0)
      (eq : g a b x * g x c d * (g b c y)⁻¹ * (g a y d)⁻¹ * w a b c d x y = 1) :
      gauge g F a b c d x y = 1 := by
    have e : (w a b c d x y : ℂ) = F a b c d x y := by simp [w,nz]
    rw [gauge,← e,← Units.val_mul,eq,Units.val_one]
  refine ⟨g,fun s => ?_,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · fin_cases s <;> exact ⟨rfl,rfl⟩
  all_goals
    refine pivot ?_ ?_
    · first | exact h.first_channel | exact h.second_channel | (refine h.scalar _ _ _ _ _ _ ?_; decide)
    apply Additive.ofMul.injective
    dsimp only [g]
    simp only [u110,u132,u213,u220,u231,u232,u233,u312,u321,u322,u323,u330,u332,u333,
      ofMul_mul,ofMul_inv,ofMul_one]
    abel

end CatLib.RankFour.AdjointSix
