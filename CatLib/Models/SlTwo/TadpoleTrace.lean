/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:55:19 +08:00
-/
module

public import CatLib.Models.SlTwo.TadpoleEdges
public import CatLib.Modular.SelfCrossing

/-! # The rotation ratio of an edge from the ribbon trace -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Tadpole
open CategoryTheory MonoidalCategory TensorLink
open scoped Classical
set_option maxHeartbeats 1500000
variable {r : ℕ}
local notation "J" => Fin (r+1)
open Category Limits MonoidalPreadditive
set_option synthInstance.maxSize 4096
set_option backward.defeqAttrib.useBackward true
variable {k : Type} [Field k] [IsAlgClosed k]
    {C : Type*} [Category.{0} C] [FusionCategory k C] {X : C} (G : Graph k r X)
open FusionCenter
variable [BraidedCategory C] (R : RibbonStructure C)
set_option backward.isDefEq.respectTransparency false

omit [BraidedCategory C] in
theorem cap_span [Simple X] [ExactPairing X X] (f : X ⊗ X ⟶ 𝟙_ C) :
    ∃ c : k, c • ε_ X X = f := by
  let E := tensorRightHomLinearEquiv k X X X (𝟙_ C)
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id k (E f ≫ (λ_ X).hom)
  refine ⟨c,E.injective ?_⟩
  have w : E (ε_ X X) = (λ_ X).inv := by
    change (ρ_ X).inv ≫ X ◁ η_ X X ≫ (α_ X X X).inv ≫ (ε_ X X) ▷ X = _
    rw [ExactPairing.coevaluation_evaluation,Iso.inv_hom_id_assoc]
  rw [map_smul,w]
  apply (cancel_mono (λ_ X).hom).mp
  rw [Linear.smul_comp,Iso.inv_hom_id,hc]

/-- With any chosen identification with the dual, closing by the
self-pairing computes the partial trace up to a common scalar. -/
theorem closure [Simple X] (s : X ≅ (Xᘁ : C)) :
    letI := exactPairingCongrRight (X := X) s
    ∃ c : k, ∀ (Z : C) (m : Z ⊗ X ⟶ Z ⊗ X),
      pivotalPartialRight R.toBraidingTwist.toPivotal m =
        c • (cup Z X ≫ m ▷ X ≫ cap Z X) := by
  let := exactPairingCongrRight (X := X) s
  let p := R.toBraidingTwist.toPivotal
  obtain ⟨c,hc⟩ := cap_span (k := k) (X := X) (X ◁ s.hom ≫ pivotalCap p X)
  refine ⟨c,fun Z m => ?_⟩
  have w : η_ X X = η_ X (Xᘁ) ≫ X ◁ s.inv := rfl
  have e : pivotalCap p X = X ◁ s.inv ≫ (c • ε_ X X) := by
    rw [hc,← whiskerLeft_comp_assoc,Iso.inv_hom_id,whiskerLeft_id,id_comp]
  change pivotalPartialRight p m = _
  simp only [pivotalPartialRight,cup,cap,w,e,whiskerLeft_comp,assoc]
  rw [associator_inv_naturality_right_assoc,whisker_exchange_assoc,
    associator_naturality_right_assoc]
  simp only [MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul]

variable [ExactPairing X X] {G} (B : Edges G)

omit [BraidedCategory C] in
theorem Edges.close (i j : J) (z : step i j ≠ 0) :
    cup (G.obj i) X ≫ (B.v i j ≫ B.u i j) ▷ X ≫ cap (G.obj i) X =
      ((B.a i j : k) / (B.a j i : k)) • 𝟙 (G.obj i) := by
  rw [comp_whiskerRight,assoc,← assoc,B.cup_proj,B.inc_cap,Linear.smul_comp,
    Linear.comp_smul,B.on j i (by rwa [step_symm]),smul_smul,div_eq_mul_inv]

theorem Edges.ratio_aux (c : k) (h : ∀ (Z : C) (m : Z ⊗ X ⟶ Z ⊗ X),
    pivotalPartialRight R.toBraidingTwist.toPivotal m = c • (cup Z X ≫ m ▷ X ≫ cap Z X))
    (i j : J) (z : step i j ≠ 0) :
    ribbonSimpleDimensionOver k R (G.label j) =
      c * ((B.a i j : k) / (B.a j i : k)) * ribbonSimpleDimensionOver k R (G.label i) := by
  have t := congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    (R.trace_cyclic (B.v i j) (B.u i j))
  change ribbonTrace k R _ (B.v i j ≫ B.u i j) =
    ribbonTrace k R _ (B.u i j ≫ B.v i j) at t
  rw [B.on i j z,ribbonTrace_partialRight_over,h,B.close i j z,smul_smul,map_smul,
    smul_eq_mul] at t
  simpa only [Graph.obj,ribbonTrace_id_eq_ribbonSimpleDimensionOver] using t.symm

theorem Edges.ratio (cl : ∃ c : k, ∀ (Z : C) (m : Z ⊗ X ⟶ Z ⊗ X),
    pivotalPartialRight R.toBraidingTwist.toPivotal m = c • (cup Z X ≫ m ▷ X ≫ cap Z X))
    (i j : J) (z : step i j ≠ 0) :
    (B.a i j : k) / (B.a j i : k) =
      ribbonSimpleDimensionOver k R (G.label j) / ribbonSimpleDimensionOver k R (G.label i) := by
  obtain ⟨c,h⟩ := cl
  let l : J := ⟨(r+1)/2,by omega⟩
  have w : step l l ≠ 0 := by simp only [step,l]; split <;> omega
  have eq := B.ratio_aux R c h l l w
  rw [div_self (Units.ne_zero _),mul_one] at eq
  have one : c = 1 := mul_right_cancel₀ (ribbonSimpleDimensionOver_ne_zero k R (G.label l))
    (eq.symm.trans (one_mul _).symm)
  have a := B.ratio_aux R c h i j z
  rw [one,one_mul] at a
  exact (eq_div_iff (ribbonSimpleDimensionOver_ne_zero k R _)).mpr a.symm

end CatLib.SlTwo.Tadpole
