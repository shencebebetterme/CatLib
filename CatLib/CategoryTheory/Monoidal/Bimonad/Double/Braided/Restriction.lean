/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:09:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.TensorCoend
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Restriction
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Strict

/-! # A bimonad isomorphism induces a strict monoidal isomorphism of module categories -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Comparison
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000

open Functor.LaxMonoidal
variable {T S : Monad C} [IsBimonad T] [IsBimonad S]
    (e : Comparison T S)

def restrict : S.Algebra ⥤ T.Algebra := Monad.algebraFunctorOfMonadHom e.i.hom

instance equivalence : e.restrict.IsEquivalence :=
  inferInstanceAs (Monad.algebraEquivOfIsoMonads e.i).inverse.IsEquivalence

theorem retr (M : T.Algebra) :
    e.restrict.obj ((Monad.algebraFunctorOfMonadHom e.i.inv).obj M) = M := by
  cases M with
  | mk X a u t =>
    change (⟨X,e.i.hom.app X ≫ e.i.inv.app X ≫ a,_,_⟩ : T.Algebra) = _
    congr 1
    exact (MonadIso.toNatIso e.i).hom_inv_id_app_assoc X a

instance iso : e.restrict.IsIso where
  bijective_obj := by
    constructor
    · suffices ∀ M : S.Algebra, (Monad.algebraFunctorOfMonadHom e.i.inv).obj
          (e.restrict.obj M) = M from Function.LeftInverse.injective this
      rintro ⟨X,a,u,t⟩
      change (⟨X,e.i.inv.app X ≫ e.i.hom.app X ≫ a,_,_⟩ : S.Algebra) = _
      congr 1
      exact (MonadIso.toNatIso e.i).inv_hom_id_app_assoc X a
    · exact fun M => ⟨_,e.retr M⟩

instance monoidal : e.restrict.Monoidal :=
  Cross.restrictMonoidal (f := e.i.hom) ⟨e.one,e.tensor⟩

theorem strict : StrictMonoidal e.restrict where
  unit := HopfDouble.identity_of_separated (Cross.separated T) _ rfl rfl
  tensor _ _ := HopfDouble.identity_of_separated (Cross.separated T) _ rfl rfl

end CatLib.Bimonad.Comparison
