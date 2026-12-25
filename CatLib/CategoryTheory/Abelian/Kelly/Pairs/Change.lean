/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:38:33 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Universal


/-! # Change of source along a linear equivalence
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Pairs
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w

variable {k : Type u} [CommRing k]
  {P : Type v} {Q : Type w} [Category.{u} P] [Category.{u} Q]
  [Preadditive P] [Preadditive Q] [Linear k P] [Linear k Q]

variable (e : P ≌ Q) [e.functor.Linear k] (A : Type*) [Category* A]
  [Preadditive A] [Linear k A]

variable (k) in
def along : Rex k P Q := ⟨e.functor,inferInstance,inferInstance⟩

local instance : e.symm.functor.Linear k := inferInstanceAs (e.inverse.Linear k)

def cancel : 𝟭 (Rex k P A) ≅ restrict (along k e.symm) A ⋙ restrict (along k e) A :=
  NatIso.ofComponents
    (fun G => ObjectProperty.isoMk _ (Functor.isoWhiskerRight e.unitIso G.obj)) (by
      intro G H f
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      exact funext fun X => (f.hom.naturality (e.unitIso.hom.app X)).symm)

theorem restrict_equivalence : (restrict (along k e) A).IsEquivalence :=
  Functor.IsEquivalence.mk' (restrict (along k e.symm) A) (cancel e.symm A) (cancel e A).symm

end CatLib.Kelly.Pairs
