/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:55:15 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Comparison
public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Tensor


/-! # Finite colimit completion commutes with tensor products

López Franco, Remark 12. The equivalence takes the exterior product
of generators to the generator given by their pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Finite
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch LinearTensorProduct

variable (k : Type u) [CommRing k]
  (X : Type u) [SmallCategory X] [Preadditive X] [Linear k X]
  (Y : Type u) [SmallCategory Y] [Preadditive Y] [Linear k Y]
  (E : Type v) [Category.{u} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]

abbrev restrictPair := both k E (embed k X) (embed k Y)

instance : (restrictPair k X Y E).IsEquivalence := by
  have := universal k X (Rex k (FiniteClosure k Y) E)
  have := universal k Y E
  exact both_equivalence k E _ _

abbrev Target := FiniteClosure k (LinearTensorProduct k X Y)

def pair : Birex k (FiniteClosure k X) (FiniteClosure k Y) (Target k X Y) :=
  (restrictPair k X Y _).objPreimage
    (separate k ⟨embed k (LinearTensorProduct k X Y),inferInstance,inferInstance⟩)

/-- The product functor evaluated on the original objects. -/
def on_generators :
    (embed k X).prod (embed k Y) ⋙ (pair k X Y).obj ≅
      exterior k X Y ⋙ embed k (LinearTensorProduct k X Y) := by
  let J := restrictPair k X Y (Target k X Y)
  let T : Lin k (LinearTensorProduct k X Y) (Target k X Y) :=
    ⟨embed k _,inferInstance,inferInstance⟩
  let a := (forgetPair k X Y _).mapIso (J.objObjPreimageIso (separate k T))
  exact Functor.curry.preimageIso
    ((evaluated k _ (embed k X) (embed k Y) (pair k X Y)).symm ≪≫ a)

theorem product_universal : (precompose (pair k X Y) E).IsEquivalence := by
  have := universal k X (Rex k (FiniteClosure k Y) E)
  have := universal k Y E
  have := universal k (LinearTensorProduct k X Y) E
  exact from_generators k E _ _ _ _ (on_generators k X Y)

theorem isKelly : IsKelly (pair k X Y) :=
  fun A _ _ _ _ => product_universal k X Y A

/-- Remark 12, with a linear equivalence and the comparison on pairs. -/
theorem equivalence :
    ∃ e : Pairs.Tensor k (FiniteClosure k X) (FiniteClosure k Y) ≌ Target k X Y,
      e.functor.Linear k ∧ e.inverse.Linear k ∧
      Nonempty ((Pairs.tensor k (FiniteClosure k X) (FiniteClosure k Y)).obj ⋙ e.functor ≅
        (pair k X Y).obj) :=
  (Pairs.isKelly k _ _).equivalent (isKelly k X Y).isDeligne

theorem criterion :
    HasDeligne k (FiniteClosure k X) (FiniteClosure k Y) ↔ Nonempty (Abelian (Target k X Y)) :=
  (isKelly k X Y).criterion

end CatLib.Kelly.Finite
