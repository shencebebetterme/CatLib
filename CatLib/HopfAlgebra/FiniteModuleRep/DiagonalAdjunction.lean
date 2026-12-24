/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:30:25 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.DiagonalExtend

/-! # Induction and restriction along the coproduct (FGS §5.5)
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra YetterDrinfeld
open scoped RingTheory.LinearMap ModuleCat
local notation "C" => FiniteModuleRep k H
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "T" => FiniteModuleRep k (B)
local notation "l₀" => (Algebra.TensorProduct.includeLeft : H →ₐ[k] B)
local notation "δ₀" => Bialgebra.comulAlgHom k H
local notation "U" => restrict k (δ₀)
local notation "F₀" => induce k H
variable (X : FiniteModuleRep k H) (Y : FiniteModuleRep k (H ⊗[k] H))

theorem from_induce (f : F₀ X ⟶ Y) (a : H) (x : X.V) :
    f.hom.hom (a ⊗ₜ[k] x) = Y.ρ ((l₀) a) (f.hom.hom ((1 : H) ⊗ₜ[k] x)) :=
  (congrArg f.hom.hom (induce_gen k H X a x)).symm.trans (f.comm _ _)

/-- Induction is free on the generator for the diagonal action. -/
def homEquiv : (F₀ X ⟶ Y) ≃ (X ⟶ (U).obj Y) where
  toFun f := generator k H X ≫ (U).map f
  invFun := extend k H X Y
  left_inv f := by
    apply hom_ext
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun h x => (from_induce k H X Y f h x).symm
  right_inv f := hom_ext (ModuleCat.hom_ext (LinearMap.ext (extension_one k H X Y f)))

theorem natural (Z : T) (g : Y ⟶ Z) (f : F₀ X ⟶ Y) :
    homEquiv k H X Z (f ≫ g) = homEquiv k H X Y f ≫ (U).map g := by
  change generator k H X ≫ (U).map (f ≫ g) = (generator k H X ≫ (U).map f) ≫ _
  rw [CategoryTheory.Functor.map_comp, assoc]

def induction : C ⥤ T :=
  Adjunction.leftAdjointOfEquiv (homEquiv k H) (natural k H)

/-- The resolvent pair in FGS §5.5. Restriction is faithful, additive
and exact for every algebra map. -/
def adjunction : induction k H ⊣ U :=
  Adjunction.adjunctionOfEquivLeft (homEquiv k H) (natural k H)

theorem induction_map {X X' : C} (f : X ⟶ X') (h : H) (x : X.V) :
    ((induction k H).map f).hom.hom (h ⊗ₜ[k] x) = h ⊗ₜ[k] f.hom.hom x :=
  induce_gen k H X' h (f.hom.hom x)

theorem unit_apply (x : X.V) :
    ((adjunction k H).unit.app X).hom.hom x = (1 : H) ⊗ₜ[k] x := rfl

theorem counit_apply (h : H) (y : Y.V) :
    ((adjunction k H).counit.app Y).hom.hom (h ⊗ₜ[k] y) = Y.ρ ((l₀) h) y := rfl

end Diagonal

end CatLib.FiniteModuleRep
