/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:36:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.ScalarFactors
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Identity
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.CoendTransport

/-! # Realizing the sum inside the Drinfeld center -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.ScalarSum
open CategoryTheory MonoidalCategory Category Limits
open Bimonad MonadAlgebras Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [CommRing k] {C : Type*} [Category* C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  {I : Type} [Finite I] {V : I → C} (s : ScalarGenerators k V) [HasFiniteBiproducts C]
open scoped Centralizer
set_option maxHeartbeats 750000

local instance braiding : BraidedCategory (Z s).Algebra := (ordinary s).matrix.braiding

abbrev lift := (relative (T := Z s) (second s)).lifted

@[instance_reducible]
def moduleHopf : HopfObj (centerCoend s).obj := Braided.ordinaryHopf (lift s)

abbrev comparison := (ordinary s).centerEquivalence.functor

local instance : (comparison s).Braided := (ordinary s).braided

def inCenter : Universal (𝟭 (Center C)) (𝟭 (Center C)) :=
  Universal.transport (comparison s) (centerCoend s)

def comparisonIso : (comparison s).obj (inCenter s).obj ≅ (centerCoend s).obj :=
  Universal.transportIso (comparison s) (centerCoend s)

def underlying : (inCenter s).obj.1 ≅
    ⨁ fun i => ⨁ fun j => (V j)ᘁ ⊗ (V i)ᘁ ⊗ ((V j)ᘁ : C)ᘁ ⊗ V i :=
  (Z s).forget.mapIso (comparisonIso s) ≪≫ decomposition s

local instance : RigidCategory (Center C) := FusionCenter.centerRigid

def inCenter_universal : IsColimit (inCenter s).cowedge := (inCenter s).isColimit

@[instance_reducible]
def centerHopf : HopfObj (inCenter s).obj :=
  Braided.onCoend (inCenter s)

theorem center_invertible : IsIso (centerHopf s).antipode :=
  Braided.onCoend_invertible (inCenter s)

end CatLib.HopfDouble.ScalarSum
