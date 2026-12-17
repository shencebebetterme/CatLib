/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:10:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.LinearDescent
public import CatLib.TensorCategory.Condensation.TensorQuotient
public import CatLib.TensorCategory.Condensation.ModuleTensor
public import CatLib.TensorCategory.Module.FiniteModules
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.TensorCategory.Module.RegularModuleHom

/-! # Finiteness and the simple tensor unit after condensation

The general finiteness results for C_A are in Module.FiniteModules.
For a commutative algebra in braided C, the relative tensor over A is
linear. Connectedness gives dim End_A(A) = 1 by free–forgetful adjunction.
See DMNO, §3.2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

namespace RightModules

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A]

instance (X Y : RightModules A) : Epi (Functor.LaxMonoidal.μ (rightModuleMonad A).forget X Y) := by
  rw [forget_tensorator]; infer_instance

instance : MonoidalPreadditive (RightModules A) :=
  monoidalPreadditiveOfEpiTensorators (rightModuleMonad A).forget

instance : MonoidalLinear k (RightModules A) :=
  monoidalLinearOfEpiTensorators (rightModuleMonad A).forget k

/-- Multiplication identifies the free module on the tensor unit with the regular module
by the unitor `𝟙 ⊗ A ≅ A`. -/
def freeUnitIso : (rightModuleMonad A).free.obj (𝟙_ C) ≅ 𝟙_ (RightModules A) :=
  freeUnitIsoRegular A

/-- Endomorphisms of the regular module satisfy `End_A(A) ≃ₗ[k] Hom_C(𝟙,A)`. -/
def unitEndLinearEquiv : (𝟙_ (RightModules A) ⟶ 𝟙_ (RightModules A)) ≃ₗ[k] (𝟙_ C ⟶ A) :=
  regularEndLinearEquiv k A

/-- For connected étale `A`, `dimₖ End_A(A) = 1` makes the tensor unit of `C_A` simple. -/
theorem simple_unit (h : IsConnectedEtaleAlgebraObject k A) : Simple (𝟙_ (RightModules A)) :=
  simple_regular_of_finrank_one k A (semisimple_of_fusion k h.1.2 _) h.2

end RightModules
end CatLib
