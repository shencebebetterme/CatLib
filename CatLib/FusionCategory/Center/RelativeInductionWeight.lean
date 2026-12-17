/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:40:42 +08:00
-/
module

public import CatLib.FusionCategory.Center.RelativeAdjunction
public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.FusionCategory.Dimension.ComplementaryRetracts

/-! # Regular Hom weights of relative induction

The two induction adjunctions compute the FP-weighted sum of relative
intertwiners from restricted central simples. The sum is bounded by the
corresponding sum of ambient Hom dimensions.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib
namespace RelativeCenter
variable {D C : Type*} [Category* D] [MonoidalCategory D] [Category* C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] (F : D ⥤ C) [F.Monoidal]

instance (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (A B : RelativeCenter F) : Module.Finite k (A ⟶ B) :=
  FiniteDimensional.of_injective ((forget F).mapLinearMap k) (forget F).map_injective

/-- Restriction transports exact pairings from the ordinary center. -/
@[instance_reducible] def restrictPairing (A B : Center C) [ExactPairing A B] :
    ExactPairing ((restrict F).obj A) ((restrict F).obj B) := by
  let H := restrict F
  exact {
    evaluation' := H.map (ε_ A B)
    coevaluation' := H.map (η_ A B)
    evaluation_coevaluation' := by
      apply Hom.ext
      have h := congrArg Center.Hom.f (ExactPairing.evaluation_coevaluation (X := A) (Y := B))
      simp only [Center.comp_f, Center.whiskerRight_f, Center.whiskerLeft_f, Center.associator_hom_f, Center.leftUnitor_hom_f, Center.rightUnitor_inv_f] at h
      exact h
    coevaluation_evaluation' := by
      apply Hom.ext
      have h := congrArg Center.Hom.f (ExactPairing.coevaluation_evaluation (X := A) (Y := B))
      simp only [Center.comp_f, Center.whiskerRight_f, Center.whiskerLeft_f, Center.associator_inv_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f] at h
      exact h }
end RelativeCenter

namespace FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] [IsFusionCategory k (Center C)] [Fintype (SimpleClass (Center C))]
  (S : ClosedSimpleClasses k C)
local notation "F" => RelativeCenter.restrict S.property.ι
local notation "R" => RelativeCenter S.property.ι
local instance : FusionCategory k (Center C) := FusionCategory.ofExisting k (Center C)

omit [IsFusionCategory k (Center C)] [Fintype (SimpleClass (Center C))] in
/-- The FP dimension of the absolute induction end in the ambient category. -/
theorem fpDim_centralInductionObj (V : C) :
    fusionFPDim k (centralInductionObj k V).1 = fusionGlobalFPDim (C := C) k * fusionFPDim k V := by
  change fusionFPDim k (inductionEnd V) = _
  rw [← fusionFPCharacter_of, character_induction_over k, fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  simp [fusionFPCharacter_of, fusionFPDim_dual_rep, sq]

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem fpDim_center_underlying (Z : Center C) : fusionFPDim k Z.1 = fusionFPDim k Z :=
  fusionFPDim_map k (Center.forget C) (fun X Y => (Functor.Monoidal.μIso _ X Y).symm)
    (Functor.Monoidal.εIso _).symm Z

private theorem absHomWeight (V : C) :
    (∑ i : SimpleClass (Center C), fusionFPDim k i.rep * (Module.finrank k (i.rep.1 ⟶ V) : ℝ)) =
      fusionGlobalFPDim (C := C) k * fusionFPDim k V := by
  let adj := (inductionAdjunction (C := C) k).2
  have h (i : SimpleClass (Center C)) : Module.finrank k (i.rep ⟶ centralInductionObj k V) =
      Module.finrank k (i.rep.1 ⟶ V) := (adjointHomLinearEquiv k adj i.rep V).finrank_eq
  rw [← fpDim_centralInductionObj V, fpDim_center_underlying, fusionFPDim_sum_simples k]
  exact Finset.sum_congr rfl fun i _ => by rw [h, mul_comm]

/-- The regular Hom weight of a relative central object is bounded by forgetting the intertwining equations. -/
theorem regularHomWeight_restrict_le (Y : R) :
    regularHomWeight k F Y ≤ fusionGlobalFPDim (C := C) k * fusionFPDim k Y.1 := by
  rw [← absHomWeight]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (fusionFPDim_rep_pos k i).le
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective (f := (RelativeCenter.forget S.property.ι).mapLinearMap k (X := (RelativeCenter.restrict S.property.ι).obj i.rep) (Y := Y))
    (RelativeCenter.forget S.property.ι).map_injective

/-- Relative induction attains the ambient weighted Hom sum of its input. -/
theorem regularHomWeight_relativeInduction (V : C) :
    regularHomWeight k F (relativeInductionObj k S V) =
      fusionGlobalFPDim (C := C) k * fusionFPDim k V := by
  rw [← absHomWeight]
  apply Finset.sum_congr rfl
  intro i _
  let A := (RelativeCenter.restrict S.property.ι).obj i.rep
  let e := (relativeInductionHomEquiv A (V := V)).symm
  let l : (A ⟶ relativeInductionObj k S V) ≃ₗ[k] (i.rep.1 ⟶ V) := {
    toEquiv := e
    map_add' f g := by
      change ((f.f + g.f) ≫ _) ≫ _ = (f.f ≫ _) ≫ _ + (g.f ≫ _) ≫ _
      simp [Preadditive.add_comp]
    map_smul' r f := by
      change ((r • f.f) ≫ _) ≫ _ = r • ((f.f ≫ _) ≫ _)
      simp [Linear.smul_comp] }
  exact congrArg (fusionFPDim k i.rep * ·) (congrArg ((↑) : ℕ → ℝ) l.finrank_eq)

end FusionCenter
end CatLib
