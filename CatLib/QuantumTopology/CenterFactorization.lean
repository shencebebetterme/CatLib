/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:04:28 +08:00
-/
module

public import CatLib.QuantumTopology.Deligne
public import CatLib.QuantumTopology.Pivotal
public import CatLib.QuantumTopology.RibbonMatrix
public import CatLib.FusionCategory.Center.NondegeneratePairs
public import CatLib.TensorCategory.ProdBraided
public import CatLib.CategoryTheory.DualityFunctor.Properties
import CatLib.TensorCategory.DrinfeldCenterFactorization.Theorems

/-! # Factorization by the two central sections of a modular category (R507)

Keep the right-hand factor's underlying linear category and reverse its
braiding. Both external functors reduce to Mathlib's central embeddings.
-/

public section
attribute [local instance] CatLib.FusionCenter.centerRigid
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory FusionCenter
open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem pairBraided (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    @CatLib.TensorCategory.IsProdBraided C _ _ _ C _ _ (reverseBraiding C) (Center C) _ _ _
      (((Center.ofBraided C).prod (reverseBraided (A := C))) ⋙ tensor (Center C)) _ :=
  CatLib.TensorCategory.Center.isProdBraided_ofBraided_ofReverseBraided

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]

theorem centerProduct (r : RibbonStructure C) (hm : r.IsModular k) :
    CatLib.TensorCategory.IsDeligneProduct k
      (((Center.ofBraided C).prod (reverseBraided (A := C))) ⋙ tensor (Center C)) := by
  let := r.toBraidingTwist.toPivotal
  have : TraceSpherical C := ⟨r.isTraceSpherical⟩
  have h : CatLib.TensorCategory.IsModular k (CatLib.TensorCategory.pivotalTwist C pivotalIso pivotalIso_naturality) := by
    rw [ribbon_pivotalTwist r]
    exact (modularCriterion k r).mpr hm
  have e := CatLib.TensorCategory.isDeligneProduct_drinfeldCenter_of_isModular_proved h
  exact (@e.2 (inferInstanceAs (Preadditive (Center C))) (inferInstanceAs (Linear k (Center C)))
    ⟨fun f g => rfl, fun a f => rfl⟩).1

open MonoidalOpposite Opposite

/-- The version of R507 with an actual opposite category as input.
The order of tensor factors in the target of duality is reversed. -/
theorem centerOppositeProduct (r : RibbonStructure C) (hm : r.IsModular k) :
    letI := Linear.opLinear k C
    CatLib.TensorCategory.IsDeligneProduct k
      (((Center.ofBraided C).prod (rightDualOpFunctor C ⋙ unmopFunctor C ⋙
        reverseBraided (A := C))) ⋙ tensor (Center C)) := by
  let := Linear.opLinear k C
  have := rightDualOpFunctor_comp_unmopFunctor_linear (C := C) k
  exact (centerProduct k r hm).prod_comp k (𝟭 C) (rightDualOpFunctor C ⋙ unmopFunctor C)

open scoped TensorProduct

theorem centerDualHom (r : RibbonStructure C) (hm : r.IsModular k) (X X' Y Y' : C) :
    let F := (Center.ofBraided C).prod (reverseBraided (A := C)) ⋙ tensor (Center C)
    ∃ e : ((X ⟶ X') ⊗[k] (Y' ⟶ Y)) ≃ₗ[k] (F.obj (X,Yᘁ) ⟶ F.obj (X',Y'ᘁ)),
      ∀ (f : X ⟶ X') (g : Y' ⟶ Y), e (f ⊗ₜ[k] g) = F.map (Prod.mkHom f (gᘁ)) := by
  let := Linear.opLinear k C
  obtain ⟨e, he⟩ := (centerOppositeProduct k r hm).exists_homEquiv X X' (op Y) (op Y')
  let o : (Y' ⟶ Y) ≃ₗ[k] (op Y ⟶ op Y') :=
    (AddEquiv.linearEquiv k { opEquiv (op Y) (op Y') with map_add' := fun _ _ => rfl }).symm
  refine ⟨(TensorProduct.congr (LinearEquiv.refl k _) o).trans e, fun f g => ?_⟩
  rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  exact he f g.op

end CatLib.QuantumTopology
