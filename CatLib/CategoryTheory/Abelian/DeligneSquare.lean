/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:33:45 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneTransport

/-! # Invariance of the Deligne universal property under a square of equivalences -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Functor
set_option backward.isDefEq.respectTransparency false

universe v u
variable {k : Type*} [Field k]
    {P Q : Type*} [Category* P] [Category* Q] [Abelian P] [Abelian Q]
    [Linear k P] [Linear k Q] (E : Type*) [Category* E] [Abelian E] [Linear k E]

namespace RightExactLinearFunctor

variable (k) (p : P ≌ Q) [p.functor.Linear k]

local instance symmLinear : p.symm.functor.Linear k :=
  inferInstanceAs (p.inverse.Linear k)

/-- Change the source of right exact functors along a linear equivalence. -/
def restrictEquivalence : RightExactLinearFunctor k Q E ⥤ RightExactLinearFunctor k P E where
  obj F := ⟨p.functor ⋙ F.obj,
    rightExactLinear_comp k E (F := p.functor) (G := F.obj)
      ⟨inferInstanceAs (PreservesFiniteColimits p.functor), inferInstance⟩ F.property⟩
  map f := ObjectProperty.homMk (whiskerLeft p.functor f.hom)

def restrictEquivalenceUnit : 𝟭 (RightExactLinearFunctor k Q E) ≅
    restrictEquivalence k E p ⋙ restrictEquivalence k E p.symm :=
  NatIso.ofComponents (fun F => ObjectProperty.isoMk _ <|
    F.obj.leftUnitor.symm ≪≫ isoWhiskerRight p.counitIso.symm F.obj) (by
    intro F G f
    ext X
    change f.hom.app X ≫ 𝟙 _ ≫ G.obj.map (p.counitIso.inv.app X) =
      (𝟙 _ ≫ F.obj.map (p.counitIso.inv.app X)) ≫ _
    rw [Category.id_comp, Category.id_comp]
    exact (f.hom.naturality (p.counitIso.inv.app X)).symm)

instance : (restrictEquivalence k E p).IsEquivalence :=
  Functor.IsEquivalence.mk' (restrictEquivalence k E p.symm)
    (restrictEquivalenceUnit k E p) (restrictEquivalenceUnit k E p.symm).symm

end RightExactLinearFunctor

namespace DeligneTensorProduct
open RightExactLinearFunctor RightExactBilinearFunctor

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Abelian A] [Abelian B] [Abelian C] [Abelian D]
    [Linear k A] [Linear k B] [Linear k C] [Linear k D]
    (T : DeligneTensorProduct.{v,u} k A B P)
    (e : A ≌ C) (d : B ≌ D) (p : P ≌ Q)
    [e.functor.Linear k] [d.functor.Linear k] [p.functor.Linear k]
    (S : RightExactBilinearFunctor k C D Q)

/-- The two ways of restricting a functor around the square are isomorphic. -/
def restrictionSquare (iso : e.functor.prod d.functor ⋙ S.obj ≅ T.tensor.obj ⋙ p.functor) :
    deligneRestriction k E S ⋙ restrictEquivalences k E e d ≅
      restrictEquivalence k E p ⋙ deligneRestriction k E T.tensor :=
  NatIso.ofComponents (fun F => ObjectProperty.isoMk _ (isoWhiskerRight iso F.obj)) (by
    intro F G f
    ext X
    exact (f.hom.naturality (iso.hom.app X)).symm)

/-- Transport the product while retaining the specified exterior functor definitionally. -/
def ofSquare (iso : e.functor.prod d.functor ⋙ S.obj ≅ T.tensor.obj ⋙ p.functor) :
    DeligneTensorProduct.{v,u} k C D Q where
  tensor := S
  universal L _ _ _ := by
    have := T.universal L
    have := Functor.isEquivalence_of_iso (restrictionSquare L T e d p S iso).symm
    exact Functor.isEquivalence_of_comp_right _ (restrictEquivalences k L e d)

end DeligneTensorProduct
end CatLib
