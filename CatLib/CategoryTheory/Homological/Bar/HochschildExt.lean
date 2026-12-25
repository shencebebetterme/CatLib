/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:04:54 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.RegularEnvelope
public import CatLib.CategoryTheory.Homological.Bar.Equivalent

/-! # Comonad cohomology over the enveloping algebra

GHS Example 2.11. The comparison with Hochschild cohomology is
relative over any commutative base. Ground projectivity of the algebra
suffices to identify it also with derived-category Ext.
-/

@[expose] public section
noncomputable section
namespace CatLib.Enveloping
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra
universe u
open AugmentedHochschild MonoidalCategory
open InternalHochschild
variable (k A : Type u) [CommRing k] [Ring A] [Algebra k A]
local notation "R" => A ⊗[k] Aᵐᵒᵖ
local notation "U" => ScalarExtension.ground k (R)
local notation "a₀" => algebraObject k A
local notation "c₀" => ScalarExtension.adjunction k (R)
local notation "b₀" => Adjunction.comp (Monad.adj (rightModuleMonad (Mon.X (a₀))))
  (Monad.adj (leftMonad (a₀)))
local notation "E" => iterated k A A

variable (M : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ))

/-- The bar complex in the original category of enveloping modules. -/
abbrev bar := Bar.complex (c₀).counit (regular k A) k M

/-- Cochains on the tensor powers of `A`, with the two actions of `M`. -/
abbrev hochschild := InternalHochschild.complex (a₀) k (ofModule k A A M)

def barIso :
    bar k A M ≅ Bar.complex (b₀).counit (InternalHochschild.regular (a₀)) k
      (bimodule (a₀) (ofModule k A A M)) :=
  Bar.equivalentIso (c₀) (b₀) (E) (forgetIso k A) k (regular k A) M
    (regularIso k A) (Iso.refl _)

/-- With no flatness or projectivity hypotheses, the two bar
constructions have isomorphic cohomology. -/
def relativeEquiv (n : ℕ) :
    (hochschild k A M).homology n ≃ₗ[k] (bar k A M).homology n :=
  (comonadEquiv (a₀) k (ofModule k A A M) n).trans
    ((HomologicalComplex.homologyFunctor _ _ n).mapIso (barIso k A M).symm).toLinearEquiv

/-- The comonad in (2.19) gives ordinary Ext at the regular bimodule
when the algebra is projective over the base. -/
def barExt [Module.Projective k A] (n : ℕ) :
    (bar k A M).homology n ≃ₗ[k] Abelian.Ext.{u} (regular k A) M n :=
  letI := projective_algebra k A
  ScalarExtension.ordinaryExt k (R) (regular k A) M (projective_underlying k A) n

def ordinaryEquiv [Module.Projective k A] (n : ℕ) :
    (hochschild k A M).homology n ≃ₗ[k] Abelian.Ext.{u} (regular k A) M n :=
  (relativeEquiv k A M n).trans (barExt k A M n)

end CatLib.Enveloping
