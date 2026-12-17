/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:00:35 +08:00
-/
module

public import CatLib.TensorCategory.Center.DimensionRatio
public import CatLib.TensorCategory.Condensation.TensorRightExact
public import CatLib.FusionCategory.Center.InducedModuleEquivalence
public import CatLib.TensorCategory.Module.InternalGenerator

/-! # The canonical central algebra of a finite tensor category (EGNO 8.12.2)

Central induction identifies the original tensor category with right modules
over the induced unit, using the inverse braiding to take relative tensors.
The induced counits give presentations by underlying central objects.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory Limits MonoidalLeftAction Functor.LaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

/-- A natural transformation of functors preserving coequalizers is an isomorphism
on an abelian category once it is an isomorphism on a family of quotient generators. -/
theorem isIso_app_of_epi_family {C D : Type*} [Category* C] [Abelian C] [Category* D]
    {F G : C ⥤ D} [PreservesColimitsOfShape WalkingParallelPair F]
    [PreservesColimitsOfShape WalkingParallelPair G] (t : F ⟶ G)
    {ι : Type*} (A : ι → C) (cover : ∀ X : C, ∃ (i : ι) (p : A i ⟶ X), Epi p)
    (iso : ∀ i, IsIso (t.app (A i))) (X : C) : IsIso (t.app X) := by
  obtain ⟨i, p, hp⟩ := cover X
  obtain ⟨j, q, hq⟩ := cover (kernel p)
  let c := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel p)
  let h := isCokernelEpiComp c q rfl
  let d := parallelPair (q ≫ kernel.ι p) 0
  let (b : WalkingParallelPair) : IsIso ((Functor.whiskerLeft d t).app b) := by
    cases b with
    | zero => exact iso j
    | one => exact iso i
  let : IsIso (Functor.whiskerLeft d t) := NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit d t _ h

namespace CentralEnd

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
attribute [local instance] FusionCenter.centerRigid
local notation "H" => TensorFunctor.unitInternalHom a
local notation "K" => FusionCenter.inducedModules a
local notation "A" => Mon.X (TensorFunctor.inducedUnitAlgebra a)

include a in
/-- Central induction is right exact because the dominant forgetful tensor functor
preserves projectives. Left exactness already follows from the adjunction. -/
theorem induction_preservesFiniteColimits : PreservesFiniteColimits I := by
  let := finiteTensor k C
  let := forget_isTensorFunctor k C
  let := (IsTensorFunctor.toQuasiTensorStructure k (Center.forget C)).preservesProjectives_of_dominant
    k (dominant_forget k)
  let := a.isRightAdjoint
  let : I.Additive := Functor.additive_of_preserves_binary_products I
  let := Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects a
  let := Functor.preservesHomology_of_preservesEpis_and_kernels I
  exact Functor.preservesFiniteColimits_of_preservesHomology I

/-- The comparison with right modules over the canonical algebra is an equivalence of categories. -/
theorem inducedModules_isEquivalence : (K).IsEquivalence := by
  let := TensorFunctor.leftAction (Center.forget C)
  let h := H
  let (X : C) : Epi (h X).eval := by
    rw [TensorFunctor.unitInternalHom_eval]
    let := epi_counit k (split_of_isAlgClosed C k) a X
    infer_instance
  let := ModuleInternalHom.faithful_of_epi_eval h
  let : PreservesFiniteColimits I := induction_preservesFiniteColimits k a
  let e : ModuleInternalHom.functor h ≅ I := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun f => by
      dsimp
      rw [Category.comp_id, Category.id_comp]
      exact FusionCenter.inducedModule_map a f)
  let := preservesFiniteColimits_of_natIso e.symm
  let : (ModuleInternalHom.comparison h).IsEquivalence :=
    (ModuleInternalHom.reconstructionOfFaithful h).isEquivalence_functor
  exact Functor.isEquivalence_of_iso (FusionCenter.inducedModulesIso a).symm

section Negative
local instance : BraidedCategory (Center C) := reverseBraiding (Center C)
local instance : IsCommMonObj (A) := FusionCenter.inducedUnit_commutative_reverse a

/-- Strong monoidality for the negative relative tensor product over the canonical algebra. -/
@[instance_reducible] def inducedModulesMonoidal : (K).Monoidal := by
  let U := (rightModuleMonad (A)).forget
  let : PreservesFiniteColimits I := induction_preservesFiniteColimits k a
  let : PreservesFiniteColimits ((K) ⋙ U) := inferInstanceAs (PreservesFiniteColimits I)
  letI := FusionCenter.inducedModulesLaxMonoidal a
  letI : IsIso (ε (K)) := (ModuleInternalHom.comparisonGeneratorIso (H)).isIso_inv
  letI (X Y : C) : IsIso (μ (K) X Y) := by
    let T := (K).obj Y
    let t : (K) ⋙ tensorRight T ⟶ tensorRight Y ⋙ (K) := {
      app V := μ (K) V Y
      naturality _ _ f := μ_natural_left (K) f Y }
    let := RightModules.preservesCoequalizers_tensorRight (K) T
    let := (tensorRightAdjunction Y (Yᘁ)).isLeftAdjoint
    let : PreservesColimitsOfShape WalkingParallelPair ((tensorRight Y ⋙ (K)) ⋙ U) :=
      inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair (tensorRight Y ⋙ I))
    let z := Functor.whiskerRight t U
    let : IsIso (U.map (μ (K) X Y)) := isIso_app_of_epi_family z (fun Z : Center C => Z.1)
      (exists_central_epi k (split_of_isAlgClosed C k))
      (fun Z => by
        let := FusionCenter.isIso_inducedModulesTensorator_free a Z Y
        exact U.map_isIso (FusionCenter.inducedModulesTensorator a Z.1 Y)) X
    exact isIso_of_reflects_iso (μ (K) X Y) U
  exact Functor.Monoidal.ofLaxMonoidal _

end Negative

/-- The equivalence of EGNO 8.12.2, on the right module objects I(X). -/
def inducedModulesEquivalence : C ≌ RightModules (A) := by
  let := inducedModules_isEquivalence k a
  exact (K).asEquivalence

/-- The equivalence has the canonical strong tensor structure for the inverse braiding. -/
@[instance_reducible] def inducedModulesEquivalenceMonoidal :
    letI := RightModules.negativeMonoidal (A)
    (inducedModulesEquivalence k a).functor.Monoidal := inducedModulesMonoidal k a

instance : (inducedModulesEquivalence k a).functor.Linear k where
  map_smul {X Y} f r := by
    apply Monad.Algebra.Hom.ext
    change I.map (r • f) = r • I.map f
    apply (a.homEquiv _ _).symm.injective
    change (I.map (r • f)).f ≫ a.counit.app Y = (r • (I.map f).f) ≫ a.counit.app Y
    erw [a.counit.naturality (r • f), Linear.smul_comp, a.counit.naturality f, Linear.comp_smul]
    rfl

end CentralEnd
end CatLib
