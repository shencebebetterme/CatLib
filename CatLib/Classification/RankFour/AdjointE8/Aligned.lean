/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:08:07 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Diagram
public import CatLib.CategoryTheory.Linear.ActionComparison

/-! # Testing the six elementary squares at a fixed input -/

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


namespace Diagram

section
variable (K : Diagram B V) (X' : D) {Z : D}

omit [Linear ℂ D] in
theorem testA {f g : B.obj (B.obj X') ⟶ Z}
    (a : K.cup.i.app X' ≫ f = K.cup.i.app X' ≫ g)
    (b : K.fork.i.app X' ≫ f = K.fork.i.app X' ≫ g) : f = g :=
  testTwo (p := K.cup.r.app X') (q := K.fork.r.app X')
    (NatTrans.congr_app K.totalA X') a b

omit [Linear ℂ D] in
theorem testY {f g : V.obj (V.obj X') ⟶ Z}
    (a : K.unit.i.app X' ≫ f = K.unit.i.app X' ≫ g)
    (b : K.single.i.app X' ≫ f = K.single.i.app X' ≫ g)
    (c : K.mixed.i.app X' ≫ f = K.mixed.i.app X' ≫ g) : f = g :=
  testThree (p := K.unit.r.app X') (q := K.single.r.app X') (r := K.mixed.r.app X')
    (NatTrans.congr_app K.totalY X') a b c

omit [Linear ℂ D] in
theorem testA_map {E : Type*} [Category* E] [Preadditive E] {Z : E}
    (R : D ⥤ E) [R.Additive] {f g : R.obj (B.obj (B.obj X')) ⟶ Z}
    (a : R.map (K.cup.i.app X') ≫ f = R.map (K.cup.i.app X') ≫ g)
    (b : R.map (K.fork.i.app X') ≫ f = R.map (K.fork.i.app X') ≫ g) : f = g := by
  have eq : K.cup.r.app X' ≫ K.cup.i.app X' + K.fork.r.app X' ≫ K.fork.i.app X' =
      𝟙 (B.obj (B.obj X')) := NatTrans.congr_app K.totalA X'
  have h := congrArg R.map eq
  erw [R.map_add,R.map_comp,R.map_comp,R.map_id] at h
  exact testTwo h a b

omit [Linear ℂ D] in
theorem testY_map {E : Type*} [Category* E] [Preadditive E] {Z : E}
    (R : D ⥤ E) [R.Additive] {f g : R.obj (V.obj (V.obj X')) ⟶ Z}
    (a : R.map (K.unit.i.app X') ≫ f = R.map (K.unit.i.app X') ≫ g)
    (b : R.map (K.single.i.app X') ≫ f = R.map (K.single.i.app X') ≫ g)
    (c : R.map (K.mixed.i.app X') ≫ f = R.map (K.mixed.i.app X') ≫ g) : f = g := by
  have eq : K.unit.r.app X' ≫ K.unit.i.app X' + K.single.r.app X' ≫ K.single.i.app X' +
      K.mixed.r.app X' ≫ K.mixed.i.app X' = 𝟙 (V.obj (V.obj X')) := NatTrans.congr_app K.totalY X'
  have h := congrArg R.map eq
  erw [R.map_add,R.map_add,R.map_comp,R.map_comp,R.map_comp,R.map_id] at h
  exact testThree h a b c

end

/-- Two elementary squares at the golden generator. -/
structure GoldenSquare (J : Diagram A Y) (K : Diagram B V)
    (p : F ⋙ B ≅ A ⋙ F) (x : X' ≅ F.obj X) : Prop where
  cup : TransportSquare.Commutes x (x ⊙ p ⊙ p) (J.cup.i.app X) (K.cup.i.app X')
  fork : TransportSquare.Commutes (x ⊙ p) (x ⊙ p ⊙ p) (J.fork.i.app X) (K.fork.i.app X')

/-- The remaining squares at the two generators. -/
structure MixedSquare (J : Diagram A Y) (K : Diagram B V)
    (p : F ⋙ B ≅ A ⋙ F) (q : F ⋙ V ≅ Y ⋙ F) (x : X' ≅ F.obj X) : Prop where
  pass : TransportSquare.Commutes (x ⊙ p ⊙ q) (x ⊙ q ⊙ p) (J.pass.hom.app X) (K.pass.hom.app X')
  unit : TransportSquare.Commutes x (x ⊙ q ⊙ q) (J.unit.i.app X) (K.unit.i.app X')
  single : TransportSquare.Commutes (x ⊙ q) (x ⊙ q ⊙ q) (J.single.i.app X) (K.single.i.app X')
  mixed : TransportSquare.Commutes (x ⊙ p ⊙ q) (x ⊙ q ⊙ q) (J.mixed.i.app X) (K.mixed.i.app X')

structure Aligned (J : Diagram A Y) (K : Diagram B V)
    (p : F ⋙ B ≅ A ⋙ F) (q : F ⋙ V ≅ Y ⋙ F) (x : X' ≅ F.obj X) : Prop
    extends J.GoldenSquare K p x, J.MixedSquare K p q x

variable {M : Coefficients} (H : J.Recouples M) (G : K.Recouples M)
    [F.Additive] [F.Linear ℂ]

include H G

theorem GoldenSquare.next (k : J.GoldenSquare K p x) : J.GoldenSquare K p (x ⊙ p) := by
  have c := k.cup.map p
  have f := k.fork.map p
  constructor
  · exact ((c.smul M.a).add ((k.fork.comp f).smul M.a)).congr
      (NatTrans.congr_app H.move X) (NatTrans.congr_app G.move X')
  · apply K.testA X'
    · apply k.cup.pre
      exact (k.cup.comp f).congr (NatTrans.congr_app H.toGolden.unit X)
        (NatTrans.congr_app G.toGolden.unit X')
    · apply k.fork.pre
      exact (c.add ((k.fork.comp f).smul (-M.a))).congr
        (NatTrans.congr_app H.stay X) (NatTrans.congr_app G.stay X')

end Diagram

end CatLib.RankFour.AdjointE8
