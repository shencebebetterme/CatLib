/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:30:40 +08:00
-/
module

public import CatLib.HopfAlgebra.Smash.Map
public import CatLib.TensorCategory.Exterior.Restriction

/-! # Restriction along smash products agrees with restriction of internal actions
-/

@[expose] public section
noncomputable section
namespace CatLib.SmashProductPresentation
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
open FiniteModuleRep MonObj
open scoped ModuleCat
local notation "C" => FiniteModuleRep k H
variable {A B : FiniteModuleRep k H} [MonObj A] [MonObj B]
  {D E : Type*} [Ring D] [Algebra k D] [Ring E] [Algebra k E]
  (s : SmashProductPresentation A D) (t : SmashProductPresentation B E)
  (f : A ⟶ B) [IsMonHom f]
local notation "F" => FiniteModuleRep.restrict k (map s t f)
local notation "G" => LeftActionModules.restrictScalars f
local notation "L" => leftActionMonad (C) A
local notation "R" => FiniteModuleRep.restrict k s.right

/-- A smash-product module restricts to its underlying `H`-module. -/
def forgetIso : (R) ≅ s.toInternal ⋙ (L).forget := Iso.refl _

/-- On restriction along `A # H → B # H` the underlying `H`-action
stays fixed and the algebra action is precomposed with `f`. -/
def restrictionIso (X : FiniteModuleRep k E) :
    s.toInternal.obj ((F).obj X) ≅ (G).obj (t.toInternal.obj X) := by
  let e : (s.toInternal.obj ((F).obj X)).A ≅ ((G).obj (t.toInternal.obj X)).A :=
    FiniteModuleRep.isoMk (Iso.refl X.V) (fun h x => by
      change X.ρ (map s t f (s.right h)) x = X.ρ (t.right h) x
      rw [map_right])
  refine Monad.Algebra.isoMk e ?_
  apply FiniteModuleRep.hom_ext
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a x
  change X.ρ (t.left (f.hom.hom a)) x = X.ρ (map s t f (s.left a)) x
  rw [map_left]

def square : (F) ⋙ s.toInternal ≅ t.toInternal ⋙ (G) :=
  NatIso.ofComponents (restrictionIso s t f) (by
    intro X Y g
    exact Monad.Algebra.Hom.ext (FiniteModuleRep.hom_ext rfl))

end CatLib.SmashProductPresentation
