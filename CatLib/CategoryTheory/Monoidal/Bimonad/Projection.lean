/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:45:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Free
public import CatLib.CategoryTheory.Monoidal.Bimonad.Preferred
public import CatLib.CategoryTheory.MonadSections
public import Mathlib.CategoryTheory.Yoneda

/-! # Projection formulas for free algebras of bimonads

Dualizability of one algebra suffices for the corresponding Hopf operator
to be invertible at every object of the base category.
-/

@[expose] public section
namespace CatLib.Bimonad
open MonadAlgebras CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable {T : Monad C} [IsBimonad T]

def rightOperator (M : T.Algebra) (X : C) :
    T.free.obj (M.A ⊗ X) ⟶ M ⊗ T.free.obj X :=
  δ T.free M.A X ≫ action M ▷ T.free.obj X

def leftOperator (X : C) (M : T.Algebra) :
    T.free.obj (X ⊗ M.A) ⟶ T.free.obj X ⊗ M :=
  δ T.free X M.A ≫ T.free.obj X ◁ action M

theorem rightOperator_unit (M : T.Algebra) (X : C) :
    T.η.app (M.A ⊗ X) ≫ (rightOperator M X).f = M.A ◁ T.η.app X := by
  change T.η.app _ ≫ δ T.toFunctor _ X ≫ M.a ▷ T.obj X = _
  rw [IsBimonad.unit_tensor_assoc,tensorHom_comp_whiskerRight,M.unit]
  simp

theorem leftOperator_unit (X : C) (M : T.Algebra) :
    T.η.app (X ⊗ M.A) ≫ (leftOperator X M).f = T.η.app X ▷ M.A := by
  change T.η.app _ ≫ δ T.toFunctor X _ ≫ T.obj X ◁ M.a = _
  rw [IsBimonad.unit_tensor_assoc,tensorHom_comp_whiskerLeft,M.unit]
  simp

theorem rightOperator_iso (M : T.Algebra) [HasLeftDual M] (X : C) :
    IsIso (rightOperator M X) := by
  let D := ᘁM
  let _ : ExactPairing D.A M.A := Compatible.underlying D M
  apply isIso_of_coyoneda_map_bijective
  intro N
  let e := (tensorLeftHomEquiv (T.free.obj X) D M N).trans
    ((freeEquiv X (D ⊗ N)).trans ((tensorLeftHomEquiv X D.A M.A N.A).symm.trans
      (freeEquiv (M.A ⊗ X) N).symm))
  suffices (fun f => rightOperator M X ≫ f) = e by rw [this]; exact e.bijective
  funext f
  apply (freeEquiv _ _).injective
  dsimp only [e,Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  change T.η.app _ ≫ (rightOperator M X).f ≫ f.f =
    (tensorLeftHomEquiv X D.A M.A N.A).symm (T.η.app X ≫
      tensorLeftHomEquiv (T.obj X) D.A M.A N.A f.f)
  rw [← Category.assoc,rightOperator_unit,tensorLeftHomEquiv_symm_naturality,Equiv.symm_apply_apply]

theorem leftOperator_iso (X : C) (M : T.Algebra) [HasRightDual M] :
    IsIso (leftOperator X M) := by
  let D := Mᘁ
  let _ : ExactPairing M.A D.A := Compatible.underlying M D
  apply isIso_of_coyoneda_map_bijective
  intro N
  let e := (tensorRightHomEquiv (T.free.obj X) M D N).trans
    ((freeEquiv X (N ⊗ D)).trans ((tensorRightHomEquiv X M.A D.A N.A).symm.trans
      (freeEquiv (X ⊗ M.A) N).symm))
  suffices (fun f => leftOperator X M ≫ f) = e by rw [this]; exact e.bijective
  funext f
  apply (freeEquiv _ _).injective
  dsimp only [e,Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  change T.η.app _ ≫ (leftOperator X M).f ≫ f.f =
    (tensorRightHomEquiv X M.A D.A N.A).symm (T.η.app X ≫
      tensorRightHomEquiv (T.obj X) M.A D.A N.A f.f)
  rw [← Category.assoc,leftOperator_unit,tensorRightHomEquiv_symm_naturality,Equiv.symm_apply_apply]

end CatLib.Bimonad
