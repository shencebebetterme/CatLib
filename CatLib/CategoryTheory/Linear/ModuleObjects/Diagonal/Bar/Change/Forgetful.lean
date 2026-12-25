/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:05:22 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Change.Monoidal
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Precompose


/-! # The endomorphism complex of a twisted form of the forgetful functor

A twist acts by its inverse on the two inputs of the tensorator.
Factor the resulting functor through the equivalence of module categories
and use the comparison of Proposition 7 for the twisted bialgebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Change
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
variable {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
local notation "𝒱" => Ground k
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
variable (x : (H ⊗[k] H)ˣ) (h : TwistEquation k x)

variable (C)

/-- The twisted form F(x) of the forgetful functor. -/
def twisted : ModuleObjects k H C ⥤ C :=
  transfer C x h ⋙ forget k (Form x h) C

instance : (twisted C x h).Monoidal :=
  inferInstanceAs (transfer C x h ⋙ forget k (Form x h) C).Monoidal

instance : (twisted C x h).Linear k := inferInstanceAs ((forget k H C).Linear k)
instance : (twisted C x h).Additive := inferInstanceAs (forget k H C).Additive

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Twisting leaves the plain functor unchanged. -/
theorem underlying : twisted C x h = forget k H C := rfl

open CategoryTheory.Functor.LaxMonoidal

variable {C} in
theorem twisted_μ (X Y : ModuleObjects k H C) :
    μ (twisted C x h) X Y = ((external X Y).ρ x.inv).asHom :=
  id_comp _

theorem twisted_ε :
    CategoryTheory.Functor.LaxMonoidal.ε (twisted C x h) = (weight x).val • 𝟙 (𝟙_ C) :=
  id_comp _

/-- Davydov, page 21. The whole cosimplicial algebra is the bar algebra
for the conjugated coproduct. -/
def barComparison :
    Tangent.AlgebraIso (algebra k (Form x h)) (endomorphisms (twisted 𝒱 x h) k) :=
  (comparison k (Form x h)).trans
    (precompose (transfer 𝒱 x h) (forget k (Form x h) 𝒱) k)

/-- The same comparison on tuples, including non-normalized twist equations. -/
def tupleComparison :
    Tangent.AlgebraIso (algebra k (Form x h)) (powerAlgebra (twisted 𝒱 x h) k) :=
  (barComparison x h).trans (algebraCoordinates (twisted 𝒱 x h) k)

end CatLib.ModuleObjects.Diagonal.Bar.Change
