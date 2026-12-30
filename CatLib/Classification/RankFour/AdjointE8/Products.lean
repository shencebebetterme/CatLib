/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:18:25 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Matched

/-! # Lifting every map from a normal word into a product -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    {F : C ⥤ D} {A Y : C} {B V : D}
open TensorLink MonoidalPreadditive FourWords

variable [F.Additive] [F.Linear ℂ] {S : Splitting A Y} {T : Splitting B V}
    {p : TensorLink F A B} {q : TensorLink F Y V}

set_option maxHeartbeats 2200000

theorem Splitting.Matched.products (H : S.Matched T p q)
    (d : SchurGenerators ℂ (Fin 4) C) (hd : d.obj = normalWords A Y)
    (i j : Fin 4) : Spanned (links p q) ((links p q i).mul (links p q j)) := by
  let L := links p q
  have base := Spanned.generator d hd L
  have u : Spanned L (TensorLink.unit F) := base 0
  have a : Spanned L p := base 1
  have ay : Spanned L (p.mul q) := base 2
  have y : Spanned L q := base 3
  have aa := u.two a H.cup H.fork S.fib.total
  have yy := u.three y ay H.vacuum H.single H.mixed S.total
  have aay : Spanned L ((p.mul p).mul q) := by
    refine (y.of_iso q.left_pair).two ay (H.cup.right q) (H.fork.right q)
      (r := S.fib.cap ▷ Y) (s := S.fib.mul ▷ Y) ?_
    exact (show S.fib.cap ▷ Y ≫ S.fib.cup ▷ Y + S.fib.mul ▷ Y ≫ S.fib.tr ▷ Y = 𝟙 _ by
      rw [← comp_whiskerRight,← comp_whiskerRight,← add_whiskerRight,S.fib.total,id_whiskerRight])
  exact FourWords.products d hd H.pass aa aay yy i j

end CatLib.RankFour.AdjointE8
