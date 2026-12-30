/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:14:25 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedModuleEquivalence
public import CatLib.TensorCategory.Condensation.AlgebraIso
public import CatLib.TensorCategory.Deequivariantization.FreeBaseChange
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # Free modules and the forgetful functor from the center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory (Center C)]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "L" => TensorFunctor.inducedUnitAlgebra a
local notation "K" => inducedModules a
local notation "T" => rightModuleMonad (Mon.X (TensorFunctor.inducedUnitAlgebra a))

def freeInduction : (T).free ≅ Center.forget C ⋙ (K) :=
  NatIso.ofComponents (freeInducedModuleIso a) (by
    intro X Y f
    apply ((T).adj.homEquiv _ _).injective
    simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk, Monad.Algebra.comp_f]
    change (T).η.app X ≫ (T).map f ≫ (freeInducedModuleIso a Y).hom.f =
      (T).η.app X ≫ (freeInducedModuleIso a X).hom.f ≫ I.map f.f
    rw [← (T).η.naturality_assoc,freeInducedModuleIso_unit,← Category.assoc,freeInducedModuleIso_unit]
    exact a.unit.naturality f)

omit [RightRigidCategory (Center C)] in
theorem unit_inductionTensorator (X Y : Center C) :
    (a.unit.app X ⊗ₘ a.unit.app Y) ≫ inductionTensorator a X.1 Y.1 = a.unit.app (X ⊗ Y) := by
  apply (a.homEquiv _ _).symm.injective
  change (((a.unit.app X).f ⊗ₘ (a.unit.app Y).f) ≫ (inductionTensorator a X.1 Y.1).f) ≫
    a.counit.app _ = (a.unit.app (X ⊗ Y)).f ≫ a.counit.app _
  erw [Category.assoc,inductionTensorator_counit, tensorHom_comp_tensorHom, a.left_triangle_components X,
    a.left_triangle_components Y, a.left_triangle_components (X ⊗ Y), id_tensorHom_id]
  rfl

variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local instance : BraidedCategory (Center C) := reverseBraiding (Center C)
local instance : IsCommMonObj (L).X := inducedUnit_commutative_reverse a
local instance : CentralMonObj (L).X := RightModules.braidedCentralMonObj (L)

/-- The tensorator of induction suffices for the free-module comparison.
Both split and nonsplit counits give this same comparison. -/
theorem freeInduction_monoidal_of_tensor [(K).Monoidal]
    (h : ∀ X Y, μ (K) X Y = inducedModulesTensorator a X Y) :
    (freeInduction a).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro X Y
  apply (cancel_epi (δ (T).free X Y)).mp
  rw [δ_μ_assoc]
  change (freeInducedModuleIso a (X ⊗ Y)).hom = _ ≫
    ((freeInducedModuleIso a X).hom ⊗ₘ (freeInducedModuleIso a Y).hom) ≫
      μ (K) X.1 Y.1 ≫ (K).map (𝟙 _)
  rw [(K).map_id,Category.comp_id,h]
  apply ((T).adj.homEquiv _ _).injective
  simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk, Monad.Algebra.comp_f]
  rw [freeInducedModuleIso_unit,CentralMonObj.generator_free_δ_assoc,
    CentralMonObj.tensorQuotient_natural_assoc,← Category.assoc,tensorHom_comp_tensorHom,
    freeInducedModuleIso_unit,freeInducedModuleIso_unit]
  erw [quotient_inducedModulesTensorator,unit_inductionTensorator]

variable [∀ X, IsSplitEpi (a.counit.app X)]
local instance : (K).Monoidal := inducedModulesMonoidal a

instance freeInduction_monoidal : (freeInduction a).hom.IsMonoidal :=
  freeInduction_monoidal_of_tensor a (fun _ _ => rfl)

end CatLib.FusionCenter
