/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:00:08 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Fourier.Semisimple
public import CatLib.TensorCategory.RelativeModular.Formula

/-! # Unimodularity via the two adjunctions of induction -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FiniteTensorCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "U" => I.obj (𝟙_ C)
local notation "A" => Sigma.fst (U)
local notation "M" => MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a))
local notation "u₀" => MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)

include k a in
/-- Shimizu 5.1. The same functor I that appears in the supplied adjunction
is left adjoint to forgetting precisely in the unimodular case. -/
theorem unimodular :
    List.TFAE [IsUnimodularCategory C, Nonempty (I ⊣ Center.forget C),
      ∃ l : (U) ⟶ 𝟙_ (Center C), l ≠ 0] := by
  let := RingCategory.simpleUnit (C := C) k
  tfae_have 1 → 2 := by
    intro h
    let := CentralEnd.finiteTensor k C
    let := CentralEnd.forget_isTensorFunctor k C
    let := CentralEnd.induction_preservesFiniteColimits k a
    let := a.right_adjoint_additive
    let := ModuleAdjunction.rightAdjoint_kLinear k a
    let := FiniteRightAdjoint.isLeftAdjoint k I
    let := FiniteLeftAdjoint.isRightAdjoint k (Center.forget C)
    let b := Adjunction.ofIsRightAdjoint (Center.forget C)
    obtain ⟨e⟩ := (RelativeModular.frobenius k b a (center_unimodular k C) h).mpr
      ⟨Iso.refl (𝟙_ C)⟩
    exact ⟨b.ofNatIsoLeft e⟩
  tfae_have 2 → 3 := by
    rintro ⟨b⟩
    let := a.right_adjoint_additive
    let := ModuleAdjunction.rightAdjoint_kLinear k a
    let e := (LinearAdjunction.homEquiv k b (𝟙_ C) (𝟙_ (Center C))).symm
    exact ⟨e.symm (𝟙 (𝟙_ C)),fun z => id_nonzero (𝟙_ C)
      (by simpa using congrArg e z)⟩
  tfae_have 3 → 1 := by
    intro w
    obtain ⟨D,hD⟩ := exists_distinguishedObject k C
    obtain ⟨i⟩ := (modular_object k a hD (𝟙_ C)).mp w
    obtain ⟨_,P,f,g,hf,hg⟩ := hD
    let := hg.projective
    let := hg.epi
    exact ⟨inferInstance,P,f,g ≫ i.inv,hf,isProjectiveCover_of_indecomposable k
      (hg.indecomposable k) _⟩
  tfae_finish

end CatLib.FusionCenter.Integrals
