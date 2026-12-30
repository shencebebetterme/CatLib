/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:46:18 +08:00
-/
module

public import CatLib.ModularFunctor.PuncturedExchange
public import CatLib.ModularFunctor.HandleExchange
public import CatLib.TensorCategory.Pivotal.PartialTrace
public import CatLib.Modular.Transparency
import CatLib.CategoryTheory.Monoidal.Duality.Evaluation

/-! # Capping off the punctured exchange

Closing the incoming seam turns the double braiding in the coend pairing into
a left partial trace. Schur's lemma cancels the outgoing dimension against
the denominator of this partial trace. The outgoing strand facing the
incoming one is the dual, so the resulting Hopf matrix has a dual index.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor

open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (r : RibbonStructure C)

local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimensionOver k r
local notation "p" => r.toBraidingTwist.toPivotal

omit [Fintype L] [IsAlgClosed k] in
theorem bendSeam_evaluation (j : L) :
    bendSeam k r (𝟙_ C) j ((λ_ _).hom ≫ ε_ j.rep (j.repᘁ)) =
      bidualCup (X := j.rep) ((p).iso.app j.rep) := by
  let X := j.rep
  let D := (Xᘁ : C)
  let B := (Dᘁ : C)
  let e := ε_ X D
  let t := rightDualTensorIso D X
  let a := @rightAdjointMate C _ _ (D ⊗ X) (𝟙_ C)
    (RightRigidCategory.rightDual _) hasRightDualUnit e
  have cap : a ≫ t.hom = η_ D B := by
    refine (rightMate_with_pairings (RightRigidCategory.rightDual _) hasRightDualTensor
      hasRightDualUnit hasRightDualUnit e).trans ?_
    rw [tensorPairing_capMate X D B]
    exact (congrArg (· ≫ η_ D B) (@rightAdjointMate_id C _ _ (𝟙_ C) hasRightDualUnit)).trans
      (Category.id_comp _)
  have h : tensorRightHomEquiv (𝟙_ C) (D ⊗ X) ((D ⊗ X)ᘁ : C) (𝟙_ C)
      ((λ_ _).hom ≫ e) = a ≫ (λ_ _).inv := by
    rw [show (λ_ _).hom ≫ e = (𝟙_ C) ◁ e ≫ (ρ_ _).hom by monoidal]
    exact @tensorRightHomEquiv_whiskerLeft_comp_evaluation C _ _ (D ⊗ X) (𝟙_ C)
      (RightRigidCategory.rightDual _) hasRightDualUnit e
  simp only [bendSeam, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_inv,
    Category.id_comp, Iso.trans_hom]
  change tensorRightHomEquiv (𝟙_ C) (D ⊗ X) ((D ⊗ X)ᘁ : C) (𝟙_ C)
    ((λ_ _).hom ≫ e) ≫ (λ_ _).hom ≫ t.hom ≫ _ = _
  rw [h, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, cap]
  rfl

omit [Fintype L] in
theorem leftPartialTrace_hopf (i j : L) :
    letI := p
    FusionCategory.leftPartialTrace i.rep (doubleBraiding i.rep (j.repᘁ : C)).hom =
      (r.sMatrix k i (fusionDualClass k j) / d j) • 𝟙 (j.repᘁ : C) := by
  let := p
  have : TraceSpherical C := ⟨r.isTraceSpherical⟩
  let := simple_rightDual k j.rep
  obtain ⟨s,hs⟩ := endomorphism_simple_eq_smul_id k
    (FusionCategory.leftPartialTrace i.rep (doubleBraiding i.rep (j.repᘁ : C)).hom)
  have tr : r.sMatrix k i (fusionDualClass k j) = s * d j := by
    change FusionCategory.hopfLinkScalar k i.rep (fusionDualClass k j).rep = _
    rw [FusionCategory.hopfLinkScalar_congr (Iso.refl _) (fusionDualClassRepIso k j)]
    change FusionCategory.scalarTrace k _ (doubleBraiding i.rep (j.repᘁ : C)).hom = _
    rw [← FusionCategory.scalarTrace_leftPartialTrace, ← hs, map_smul,
      smul_eq_mul, FusionCategory.scalarTrace_id, FusionCategory.qdim_rightDual]
    apply congrArg (s * ·)
    exact TensorCategory.endScalar_eq_unitEndEquiv k ((p).dim j.rep)
  rw [tr, mul_div_cancel_right₀ _ (ribbonSimpleDimensionOver_ne_zero k r j)]
  exact hs.symm

omit [Fintype L] [IsAlgClosed k] in
theorem cup_pairingTangle (X Y : C) :
    letI := p
    bidualCup ((p).iso.app X) ▷ ((Yᘁ : C) ⊗ Y) ≫ TensorCategory.rightCoendPairingTangle X Y =
      (λ_ _).hom ≫ FusionCategory.leftPartialTrace X (doubleBraiding X (Yᘁ : C)).hom ▷ Y ≫
        ε_ Y (Yᘁ) := by
  let := p
  change FusionCategory.pivotalCoevaluation X ▷ ((Yᘁ : C) ⊗ Y) ≫ _ = _
  dsimp only [TensorCategory.rightCoendPairingTangle, FusionCategory.leftPartialTrace,
    doubleBraiding, Iso.trans_hom]
  rw [MonoidalCategory.tensorHom_def]
  monoidal

theorem puncturedExchange_vacuum (hm : r.IsModular k) (δ : kˣ) (i j : L) :
    seamCoordinates k (𝟙_ C) (puncturedExchange k r hm δ (𝟙_ C)
      (bidualCup (X := i.rep) ((p).iso.app i.rep) ≫ handleLeg k i.rep)) j =
       (r.sMatrix k i (fusionDualClass k j) / (δ : k)) • bidualCup (X := j.rep) ((p).iso.app j.rep) := by
  rw [puncturedExchange_entry k r hm δ (X := i.rep), cup_pairingTangle k r, leftPartialTrace_hopf k r,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, id_whiskerRight,
    Category.id_comp, map_smul, bendSeam_evaluation, smul_smul]
  congr 1
  field_simp [ribbonSimpleDimensionOver_ne_zero k r j]

end CatLib.ModularFunctor
