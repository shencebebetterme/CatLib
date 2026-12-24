/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:12:21 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Transport
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import CatLib.CategoryTheory.Homological.Bar.ResolutionIndependence

/-! # Resolution-level tensor adjunctions

Apply tensoring to every term of a relative resolution. The Hom
adjunction transports cycles and boundaries term by term.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MonoidalCategory

namespace Augmented.Resolves

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
  [MonoidalCategory D] {U : C ⥤ D} [U.Monoidal] {P Q : Augmented C}
  (hP : P.Resolves U)
include hP

theorem right (Y : C) : (P.map (tensorRight Y)).Resolves U := by
  let := (tensorRightAdjunction Y Yᘁ).isLeftAdjoint
  let := (tensorRightAdjunction (ᘁY) Y).isRightAdjoint
  exact hP.map (fun {_} h => h.tensorRight Y) (fun {_ _ _} h => h.right Y)

theorem left (Y : C) : (P.map (tensorLeft Y)).Resolves U := by
  let := (tensorLeftAdjunction (ᘁY) Y).isLeftAdjoint
  let := (tensorLeftAdjunction Y Yᘁ).isRightAdjoint
  exact hP.map (fun {_} h => h.tensorLeft Y) (fun {_ _ _} h => h.left Y)

end Augmented.Resolves

namespace Augmented

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C] (P : Augmented C)
  (V V' : C) [ExactPairing V V'] (Y : C) (n : ℕ)

def rightTransfer :
    ((P.map (tensorRight V)).complex k Y).homology n ≃ₗ[k]
      (P.complex k (Y ⊗ V')).homology n :=
  P.transfer k (tensorRight V) (fun Z => tensorRightHomLinearEquiv k Z V V' Y)
    (by
      intro Z Z' f t
      change tensorRightHomEquiv Z V V' Y (f ▷ V ≫ t) = f ≫ tensorRightHomEquiv Z' V V' Y t
      rw [← Equiv.eq_symm_apply, tensorRightHomEquiv_symm_naturality,
        Equiv.symm_apply_apply]) n

def leftTransfer :
    ((P.map (tensorLeft V')).complex k Y).homology n ≃ₗ[k]
      (P.complex k (V ⊗ Y)).homology n :=
  P.transfer k (tensorLeft V') (fun Z => tensorLeftHomLinearEquiv k Z V V' Y)
    (by
      intro Z Z' f t
      change tensorLeftHomEquiv Z V V' Y (V' ◁ f ≫ t) = f ≫ tensorLeftHomEquiv Z' V V' Y t
      rw [← Equiv.eq_symm_apply, tensorLeftHomEquiv_symm_naturality,
        Equiv.symm_apply_apply]) n

/-- Change only the target by an isomorphism. -/
def targetTransfer {Y' : C} (e : Y ≅ Y') :
    (P.complex k Y).homology n ≃ₗ[k] (P.complex k Y').homology n :=
  P.transfer k (𝟭 C) (fun Z => Linear.homCongr k (Iso.refl Z) e) (by
    intro Z Z' f t
    simp [Linear.homCongr]) n

end Augmented

end CatLib
