/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:10:43 +08:00
-/
module

public import CatLib.TensorCategory.Center.FiniteBraidedLift
public import CatLib.FusionCategory.Center.FreeInduction

/-! # Free induction and monoidal descent between two finite tensor categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
open scoped CentralMonObj
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

section Square
open MonoidallyIsomorphic
variable {X Y W X' Y' W' : Type*} [Category* X] [Category* Y] [Category* W]
  [Category* X'] [Category* Y'] [Category* W']
  [MonoidalCategory X] [MonoidalCategory Y] [MonoidalCategory W]
  [MonoidalCategory X'] [MonoidalCategory Y'] [MonoidalCategory W']
  (E : X ⥤ X') (U : X ⥤ Y) (U' : X' ⥤ Y') (K : Y ⥤ W) (K' : Y' ⥤ W')
  (D : W ⥤ W') [E.Monoidal] [U.Monoidal] [U'.Monoidal] [K.Monoidal]
  [K'.Monoidal] [D.Monoidal] [K'.IsEquivalence]

theorem descend_between (J : X ⥤ W) (J' : X' ⥤ W') [J.Monoidal] [J'.Monoidal]
    (i : MonoidallyIsomorphic J (U ⋙ K)) (i' : MonoidallyIsomorphic J' (U' ⋙ K'))
    (j : MonoidallyIsomorphic (E ⋙ J') (J ⋙ D)) :
    letI : K'.asEquivalence.functor.Monoidal := (inferInstance : K'.Monoidal)
    letI := K'.asEquivalence.inverseMonoidal
    MonoidallyIsomorphic (E ⋙ U') (U ⋙ (K ⋙ D) ⋙ K'.asEquivalence.inverse) := by
  let : K'.asEquivalence.functor.Monoidal := (inferInstance : K'.Monoidal)
  let := K'.asEquivalence.inverseMonoidal
  have p := MonoidallyIsomorphic.unit K'.asEquivalence
  have t := (assoc E U' K').trans ((i'.symm.whiskerLeft E).trans (j.trans
    ((i.whiskerRight D).trans (assoc U K D))))
  exact (MonoidallyIsomorphic.rightUnitor _).symm.trans ((p.whiskerLeft _).trans
    ((assoc _ _ _).symm.trans ((t.whiskerRight _).trans (assoc _ _ _))))

end Square

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
attribute [local instance] centerRigid CentralEnd.finiteTensor
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FiniteTensorCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "L" => TensorFunctor.inducedUnitAlgebra a
local notation "K" => inducedModules a
local notation "T" => rightModuleMonad (Mon.X (TensorFunctor.inducedUnitAlgebra a))
local instance negativeBraiding : BraidedCategory (Center C) := reverseBraiding (Center C)
local instance reverseComm : IsCommMonObj (L).X := inducedUnit_commutative_reverse a
local instance reverseCentral : CentralMonObj (L).X := RightModules.braidedCentralMonObj (L)

theorem freeInduction_finite :
    letI := CentralEnd.inducedModulesMonoidal k a
    (freeInduction a).hom.IsMonoidal := by
  let := CentralEnd.inducedModulesMonoidal k a
  apply isMonoidal_of_tensor
  intro X Y
  apply (cancel_epi (δ (T).free X Y)).mp
  rw [δ_μ_assoc]
  change (freeInducedModuleIso a (X ⊗ Y)).hom = _ ≫
    ((freeInducedModuleIso a X).hom ⊗ₘ (freeInducedModuleIso a Y).hom) ≫
      μ (K) X.1 Y.1 ≫ (K).map (𝟙 _)
  rw [(K).map_id,Category.comp_id]
  apply ((T).adj.homEquiv _ _).injective
  simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk, Monad.Algebra.comp_f]
  rw [freeInducedModuleIso_unit,CentralMonObj.generator_free_δ_assoc,
    CentralMonObj.tensorQuotient_natural_assoc,← Category.assoc,tensorHom_comp_tensorHom,
    freeInducedModuleIso_unit,freeInducedModuleIso_unit]
  erw [quotient_inducedModulesTensorator,unit_inductionTensorator]

end CatLib.FusionCenter
