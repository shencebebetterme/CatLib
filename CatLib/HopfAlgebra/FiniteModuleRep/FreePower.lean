/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:00:46 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.FreeFinite
public import CatLib.CategoryTheory.Homological.Bar.ReductionIso
public import CatLib.CategoryTheory.Homological.AugmentedHochschildFaces
public import CatLib.TensorCategory.CoendReconstruction.HochschildEntries

/-! # Coordinates on the reduced bar complex of an augmented algebra
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
local notation "U" => forgetFinite k H
open AugmentedHochschild MatrixCoefficient
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
variable (ε : H →ₐ[k] k)
local notation "a₀" => freeFiniteAdjunction k H
local notation "T" => Adjunction.toMonad (a₀)
local notation "K" => characterModule k H ε
local notation "M" => CategoryTheory.Functor.obj (Monad.comparison (a₀)) (K)
local notation "P" => MonadBar.term (T) (Monad.Algebra.A (M))
local notation "A" => algebraObject k H
local notation "V" => ModuleCat.of k H
local notation "Q" => InternalHochschild.power (C := ModuleCat k) (A)
local notation "W" => ModuleCat.of k k

/-- The n-fold iterate of the free module monad on the character. -/
def freePowerIso : (n : ℕ) → (P n).obj ≅ Q n
  | 0 => Iso.refl _
  | n+1 => whiskerLeftIso (V) (freePowerIso n)

/-- Pure tensors in the iterates of the monad. -/
def pureBar : (n : ℕ) → (Fin n → H) → (P n).obj
  | 0, _ => (1 : k)
  | n+1, w => (w 0) ⊗ₜ[k] pureBar n (w ∘ Fin.succ)

theorem freePowerIso_inv (n : ℕ) (w : Fin n → H) :
    (freePowerIso k H ε n).inv.hom (purePower (V) n w) = pureBar k H ε n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change w 0 ⊗ₜ[k] (freePowerIso k H ε n).inv.hom
      (purePower (V) n (w ∘ Fin.succ)) = _
    rw [ih]
    rfl

/-- Identify reduced bar cochains with Hochschild cochains. -/
def freeCochain (n : ℕ) : (P n ⟶ (M).A) ≃ₗ[k] (Q n ⟶ W) :=
  LinearEquiv.trans
    (show (P n ⟶ (M).A) ≃ₗ[k] ((P n).obj ⟶ W) from
      { toFun := fun f => f.hom
        invFun := fun f => InducedCategory.homMk f
        left_inv := by intro; rfl
        right_inv := by intro; rfl
        map_add' := by intros; rfl
        map_smul' := by intros; rfl })
    (Linear.homCongr k (freePowerIso k H ε n) (Iso.refl _))

theorem freeCochain_pure (n : ℕ) (f : P n ⟶ (M).A) (w : Fin n → H) :
    (freeCochain k H ε n f).hom (purePower (V) n w) =
      f.hom.hom (pureBar k H ε n w) := by
  change f.hom.hom ((freePowerIso k H ε n).inv.hom (purePower (V) n w)) = _
  rw [freePowerIso_inv]

end CatLib.FiniteModuleRep
