/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:08:43 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Aligned

/-! # The overlaps YAA and YYA propagate the A action -/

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
    [F.Linear ℂ]

variable (k : J.Aligned K p q x) (w : J.MixedSquare K p q (x ⊙ p))

include H G k w

set_option maxHeartbeats 1600000


omit [F.Linear ℂ] in
theorem afterY : J.GoldenSquare K p (x ⊙ q) := by
  constructor
  · exact ((k.cup.map q).comp (w.pass.comp (k.pass.map p))).congr
      (NatTrans.congr_app H.vacuum X) (NatTrans.congr_app G.vacuum X')
  · apply k.pass.cancel
    exact ((k.fork.map q).comp (w.pass.comp (k.pass.map p))).congr
      (NatTrans.congr_app H.split X) (NatTrans.congr_app G.split X')

theorem pass_afterY [V.Additive] :
    TransportSquare.Commutes (x ⊙ q ⊙ p ⊙ q) (x ⊙ q ⊙ q ⊙ p)
      (J.pass.hom.app (Y.obj X)) (K.pass.hom.app (V.obj X')) := by
  apply (k.pass.map q).cancel
  apply K.testY (B.obj X')
  · apply w.unit.pre
    exact (k.unit.map p).congr (NatTrans.congr_app H.double X) (NatTrans.congr_app G.double X')
  · apply w.single.pre
    exact (k.pass.comp (k.single.map p)).congr
      (NatTrans.congr_app H.trivalent X) (NatTrans.congr_app G.trivalent X')
  · apply K.testA_map X' V
    · apply (k.cup.map q).pre_comp w.mixed
      exact (((k.cup.map q).comp (w.pass.comp (k.mixed.map p))).smul (M.z^2)).congr
        (NatTrans.congr_app H.scalar X) (NatTrans.congr_app G.scalar X')
    · apply (k.fork.map q).pre_comp w.mixed
      exact (((k.fork.map q).comp (w.pass.comp (k.mixed.map p))).smul M.z).congr
        (NatTrans.congr_app H.edge X) (NatTrans.congr_app G.edge X')

end Diagram.Aligned

end CatLib.RankFour.AdjointE8
