/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:57:45 +08:00
-/
import CatLib.TensorCategory.Equivariantization.RepLinear

/-! Standalone client for the central copy `Repₖ(G) ⥤ Z(Cᴳ)`. -/

open CategoryTheory MonoidalCategory Limits CatLib CategoricalGroupAction EquivariantObject
open scoped TensorProduct
noncomputable section

universe u
variable (k G : Type u) [Field k] [Group G] (C : Type*) [Category* C]
  [MonoidalCategory C] [Abelian C] [Linear k C] [HasFiniteBiproducts C]
  [CategoricalGroupAction G C] [MonoidalGroupAction G C]
  [∀ g : G, (act C g).Linear k] [MonoidalPreadditive C] [MonoidalLinear k C]

local notation "K" => RegularRep.functor k G C
local notation "a" => RegularRep.frame k G C

example : (K).Braided := inferInstance
example : (K).Linear k := inferInstance
example (V W : FDRep k G) (v : V) (w : W) :
    (λ_ (𝟙_ C)).inv ≫ ((a).ι V v ⊗ₘ (a).ι W w) ≫ (Functor.LaxMonoidal.μ (K) V W).f.hom =
      (a).ι (V ⊗ W) (v ⊗ₜ[k] w) := (a).tensor V W v w

example (scalar : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    ((K) ⋙ Center.forget (EquivariantObject G C)).FullyFaithful :=
  (a).underlyingFullyFaithful scalar

example (scalar : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    (K).FullyFaithful := (a).fullyFaithful scalar

#print axioms CatLib.EquivariantObject.RegularRep.functorBraided
#print axioms CatLib.EquivariantObject.RegularRep.functorLinear
#print axioms CatLib.EquivariantObject.RegularRep.frame
#print axioms CatLib.EquivariantObject.RepFrame.vectorEquiv
#print axioms CatLib.EquivariantObject.RepFrame.underlyingFullyFaithful
#print axioms CatLib.EquivariantObject.RepFrame.fullyFaithful
