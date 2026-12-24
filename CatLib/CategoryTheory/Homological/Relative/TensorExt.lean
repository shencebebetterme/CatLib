/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:13:06 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.TensorResolution

/-! # Duality in relative Ext

The counit resolution of a tensor product may be replaced by
a tensored resolution via the comparison theorem. No duality on
the target of the forgetful functor is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Bar

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
  {U : C ⥤ D} {L : D ⥤ C} [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (a : L ⊣ U) (k : Type*) [CommRing k] [Linear k C]

local notation "P" => augmented (Adjunction.counit a)
local notation "r" => resolution a

open MonoidalCategory
variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [MonoidalLinear k C]
  [MonoidalCategory D] [U.Monoidal] (X Y : C) (n : ℕ)

/-- Move a right tensor factor across relative Ext. -/
def rightAdjunction (V V' : C) [ExactPairing V V'] :
    relativeExt a (X ⊗ V) k Y n ≃ₗ[k] relativeExt a X k (Y ⊗ V') n :=
  (Augmented.resolutionEquiv k ((r X).right V) (r (X ⊗ V)) (Iso.refl _) Y n).trans
    ((P X).rightTransfer k V V' Y n)

/-- Move a left tensor factor across relative Ext. -/
def leftAdjunction (V V' : C) [ExactPairing V V'] :
    relativeExt a (V' ⊗ X) k Y n ≃ₗ[k] relativeExt a X k (V ⊗ Y) n :=
  (Augmented.resolutionEquiv k ((r X).left V') (r (V' ⊗ X)) (Iso.refl _) Y n).trans
    ((P X).leftTransfer k V V' Y n)

/-- FGS Corollary 3.3, with the unit in the first slot. -/
def fromUnit :
    relativeExt a X k Y n ≃ₗ[k] relativeExt a (𝟙_ C) k (Y ⊗ Xᘁ) n :=
  (Augmented.resolutionEquiv k ((r (𝟙_ C)).right X) (r X) (λ_ X) Y n).trans
    ((P (𝟙_ C)).rightTransfer k X Xᘁ Y n)

/-- FGS Corollary 3.3, with the unit in the second slot. -/
def toUnit :
    relativeExt a X k Y n ≃ₗ[k] relativeExt a (X ⊗ ᘁY) k (𝟙_ C) n :=
  ((rightAdjunction a k X (𝟙_ C) n (ᘁY) Y).trans
    ((P X).targetTransfer k (𝟙_ C ⊗ Y) n (λ_ Y))).symm

end Bar

end CatLib
