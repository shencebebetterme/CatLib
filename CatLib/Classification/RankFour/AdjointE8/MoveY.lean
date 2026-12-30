/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:09:29 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.MoveA

/-! # The two multiplicity-three blocks propagate the Y action -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open ActionComparison
variable {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear ℂ C] [Linear ℂ D] {F : C ⥤ D}
    {A Y : C ⥤ C} {B V : D ⥤ D} {J : Diagram A Y} {K : Diagram B V}
    {p : F ⋙ B ≅ A ⋙ F} {q : F ⋙ V ≅ Y ⋙ F}
    {X : C} {X' : D} {x : X' ≅ F.obj X}
local infixl:77 " ⊙ " => ActionComparison.step

namespace Diagram.Aligned
variable {M : Coefficients} (H : J.Recouples M) (G : K.Recouples M)
    [F.Additive] [F.Linear ℂ]

variable (k : J.Aligned K p q x) (w : J.MixedSquare K p q (x ⊙ p))

include H G k w

set_option maxHeartbeats 1600000

/-- The six squares persist after adjoining the trivalent letter. -/
theorem nextY [V.Additive] : J.Aligned K p q (x ⊙ q) := by
  have p₀ := k.unit.map q
  have p₁ := k.single.comp (k.single.map q)
  have p₂ := (k.cup.map q).comp (w.mixed.comp (k.mixed.map q))
  have r₀ := k.mixed.comp (k.single.map q)
  have r₁ := w.single.comp (k.mixed.map q)
  have r₂ := (k.fork.map q).comp (w.mixed.comp (k.mixed.map q))
  refine ⟨afterY H G k w,pass_afterY H G k w,?_,?_,?_⟩
  · exact (((p₀.smul M.b00).add (p₁.smul M.b01)).add (p₂.smul M.b02)).congr
      (NatTrans.congr_app H.triple.b0 X) (NatTrans.congr_app G.triple.b0 X')
  · apply K.testY X'
    · apply k.unit.pre
      exact ((k.unit.comp (k.single.map q)).smul M.e).congr
        (NatTrans.congr_app H.triple.unit X) (NatTrans.congr_app G.triple.unit X')
    · apply k.single.pre
      exact (((p₀.smul M.b10).add (p₁.smul M.b11)).add (p₂.smul M.b12)).congr
        (NatTrans.congr_app H.triple.b1 X) (NatTrans.congr_app G.triple.b1 X')
    · apply k.mixed.pre
      exact (((r₀.smul M.c00).add (r₁.smul M.c01)).add (r₂.smul M.c02)).congr
        (NatTrans.congr_app H.triple.c0 X) (NatTrans.congr_app G.triple.c0 X')
  · apply (k.pass.map q).cancel
    apply K.testY (B.obj X')
    · apply w.unit.pre
      exact ((w.unit.comp (k.mixed.map q)).smul M.h).congr
        (NatTrans.congr_app H.triple.scalar X) (NatTrans.congr_app G.triple.scalar X')
    · apply w.single.pre
      exact (((r₀.smul M.c10).add (r₁.smul M.c11)).add (r₂.smul M.c12)).congr
        (NatTrans.congr_app H.triple.c1 X) (NatTrans.congr_app G.triple.c1 X')
    · apply K.testA_map X' V
      · apply (k.cup.map q).pre_comp w.mixed
        exact (((p₀.smul M.b20).add (p₁.smul M.b21)).add (p₂.smul M.b22)).congr
          (NatTrans.congr_app H.triple.b2 X) (NatTrans.congr_app G.triple.b2 X')
      · apply (k.fork.map q).pre_comp w.mixed
        exact (((r₀.smul M.c20).add (r₁.smul M.c21)).add (r₂.smul M.c22)).congr
          (NatTrans.congr_app H.triple.c2 X) (NatTrans.congr_app G.triple.c2 X')

end Diagram.Aligned

end CatLib.RankFour.AdjointE8
