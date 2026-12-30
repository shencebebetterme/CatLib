/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:38:41 +08:00
-/
module

public import CatLib.ModularFunctor.HandleCoend
public import CatLib.ModularFunctor.BlockSewing
public import CatLib.Modular.NondegenerateSMatrix
import CatLib.TensorCategory.NondegeneratePairing

/-! # The linked exchange of a one-holed handle

Use the right dual first on both sides. In the outgoing channel we
bend the pair of strands back by the ribbon pivotal structure. Before
bending, the matrix kernel is the Hopf pairing, with a factor equal to
the outgoing quantum dimension divided by the chosen rank. Its
invertibility on every puncture follows from nondegeneracy of the
pairing on the *object*, not just its action on the vacuum block.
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
local notation "P" => (fun i : SimpleClass C => ((SimpleClass.rep i)ᘁ : C) ⊗ SimpleClass.rep i)
local notation "H" => handleObject (C := C) k
local notation "d" => ribbonSimpleDimensionOver k r

/-- The canonical Hopf pairing on the handle used for surface blocks. -/
def handlePairing : H ⊗ H ⟶ 𝟙_ C :=
  (TensorCategory.existsUnique_isRightCoendPairing (handleCoend k)).choose

theorem handlePairing_spec :
    TensorCategory.IsRightCoendPairing (H) (handleLeg k) (handlePairing k) :=
  (TensorCategory.existsUnique_isRightCoendPairing (handleCoend k)).choose_spec.1

/-- Nondegeneracy of the pairing on the existing handle object and
modularity of the ribbon structure are equivalent. -/
theorem isModular_iff_handlePairing :
    r.IsModular k ↔ IsIso (pairingTranspose (handlePairing (C := C) k)) :=
  (r.isModular_iff_trivialMuger k).trans
    ((handlePairing_spec k).toLeft.nondegenerate_iff_muger k).symm

/-- The change from the incoming to the outgoing handle marking,
with the second cut still open. -/
def linkedCut (hm : r.IsModular k) (U : C) :
    (U ⟶ H) ≃ₗ[k] (U ⊗ H ⟶ 𝟙_ C) :=
  letI := (isModular_iff_handlePairing k r).mp hm
  Linear.homCongr k (Iso.refl U) (asIso (pairingTranspose (handlePairing k)) ≪≫
    (λ_ (Hᘁ : C)).symm) ≪≫ₗ
    (tensorRightHomLinearEquiv k U H (Hᘁ : C) (𝟙_ C)).symm

theorem linkedCut_apply (hm : r.IsModular k) (U : C) (x : U ⟶ H) :
    linkedCut k r hm U x = x ▷ H ≫ handlePairing k := by
  apply (tensorRightHomLinearEquiv k U H (Hᘁ : C) (𝟙_ C)).injective
  rw [linkedCut, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]
  have h := tensorRightHomEquiv_whiskerRight_comp_evaluation
    (x ≫ pairingTranspose (handlePairing k))
  unfold FusionCenter.pairingTranspose at h
  rw [comp_whiskerRight, Category.assoc,
    TensorCategory.pairingTranspose_whiskerRight_comp_evaluation] at h
  rw [Category.assoc] at h
  exact h.symm

/-- The outgoing presentation of a handle as forms on each channel. -/
def seamForms (U : C) : (U ⊗ H ⟶ 𝟙_ C) ≃ₗ[k] ((j : L) → U ⊗ P j ⟶ 𝟙_ C) :=
  tensorLeftHomLinearEquiv k H (ᘁU : C) U (𝟙_ C) ≪≫ₗ
    Linear.homCongr k (seamIso k) (Iso.refl _) ≪≫ₗ
    biproductHomLinearEquiv (C := C) k (P) _ ≪≫ₗ
    LinearEquiv.piCongrRight fun j : L =>
      (tensorLeftHomLinearEquiv k (P j) (ᘁU : C) U (𝟙_ C)).symm

theorem seamForms_apply (U : C) (f : U ⊗ H ⟶ 𝟙_ C) (j : L) :
    seamForms k U f j = U ◁ handleLeg k j.rep ≫ f := by
  let g := tensorLeftHomEquiv H (ᘁU : C) U (𝟙_ C)
  change (tensorLeftHomEquiv (P j) (ᘁU : C) U (𝟙_ C)).symm
    (biproduct.ι (P) j ≫ (((seamIso k).inv ≫ g f) ≫ 𝟙 _)) = _
  rw [Category.comp_id, ← Category.assoc, ← seamLeg_simple k j]
  change (tensorLeftHomEquiv (P j) (ᘁU : C) U (𝟙_ C)).symm (handleLeg k j.rep ≫ g f) = _
  rw [tensorLeftHomEquiv_symm_naturality]
  exact congrArg (U ◁ handleLeg k j.rep ≫ ·) (g.symm_apply_apply f)

/-- The ribbon pivotal isomorphism identifies the dual of each
two-legged channel with the channel itself. -/
def bendSeam (U : C) (j : L) : (U ⊗ P j ⟶ 𝟙_ C) ≃ₗ[k] (U ⟶ P j) :=
  tensorRightHomLinearEquiv k U (P j) ((P j)ᘁ : C) (𝟙_ C) ≪≫ₗ
    Linear.homCongr k (Iso.refl U) ((λ_ _) ≪≫ rightDualTensorIso (j.repᘁ : C) j.rep ≪≫
      whiskerLeftIso (j.repᘁ : C) (r.toBraidingTwist.toPivotal.iso.app j.rep).symm)

/-- Coordinates in the marking with the dual strand first. -/
def seamCoordinates (U : C) : (U ⟶ H) ≃ₗ[k] ((j : L) → U ⟶ P j) :=
  Linear.homCongr k (Iso.refl _) (seamIso k) ≪≫ₗ homBiproductLinearEquiv k U (P)

/-- The linked exchange with rank parameter δ. The nonzero parameter
can be varied independently of nondegeneracy. -/
def puncturedExchange (hm : r.IsModular k) (δ : kˣ) (U : C) :
    (U ⟶ H) ≃ₗ[k] (U ⟶ H) :=
  linkedCut k r hm U ≪≫ₗ seamForms k U ≪≫ₗ
    LinearEquiv.piCongrRight (fun j : L => bendSeam k r U j ≪≫ₗ
      LinearEquiv.smulOfUnit (Units.mk0 (d j / (δ : k))
        (div_ne_zero (ribbonSimpleDimensionOver_ne_zero k r j) δ.ne_zero))) ≪≫ₗ
    (seamCoordinates k U).symm

theorem puncturedExchange_apply (hm : r.IsModular k) (δ : kˣ) (U : C)
    (x : U ⟶ H) (j : L) :
    seamCoordinates k U (puncturedExchange k r hm δ U x) j =
      (d j / (δ : k)) • bendSeam k r U j ((x ⊗ₘ handleLeg k j.rep) ≫ handlePairing k) := by
  simp only [puncturedExchange, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.piCongrRight_apply, seamForms_apply, linkedCut_apply,
    tensorHom_def', Category.assoc]
  rfl

/-- The matrix entry at *any* puncture. The input may even be a seam
with a nonsimple label. The linked diagram closes the two outer pairs
after the double braiding of the inner strands. -/
theorem puncturedExchange_entry (hm : r.IsModular k) (δ : kˣ) {U X : C}
    (x : U ⟶ (Xᘁ : C) ⊗ X) (j : L) :
    seamCoordinates k U (puncturedExchange k r hm δ U (x ≫ handleLeg k X)) j =
      (d j / (δ : k)) • bendSeam k r U j
        (x ▷ P j ≫ TensorCategory.rightCoendPairingTangle X j.rep) := by
  rw [puncturedExchange_apply, ← (handlePairing_spec k).2 X j.rep,
    ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

omit [IsAlgClosed k] in
theorem seamCoordinates_natural {U W : C} (a : W ⟶ U) (x : U ⟶ H) (j : L) :
    seamCoordinates k W (a ≫ x) j = a ≫ seamCoordinates k U x j := by
  simp only [seamCoordinates, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_inv,
    Category.id_comp, Category.assoc]
  exact Category.assoc a _ _

omit [IsAlgClosed k] [Fintype L] in
theorem bendSeam_natural {U W : C} (a : W ⟶ U) (j : L) (x : U ⊗ P j ⟶ 𝟙_ C) :
    bendSeam k r W j (a ▷ P j ≫ x) = a ≫ bendSeam k r U j x := by
  have h : tensorRightHomLinearEquiv k W (P j) ((P j)ᘁ : C) (𝟙_ C) (a ▷ P j ≫ x) =
      a ≫ tensorRightHomLinearEquiv k U (P j) ((P j)ᘁ : C) (𝟙_ C) x := by
    let t (V : C) := tensorRightHomEquiv V (P j) ((P j)ᘁ : C) (𝟙_ C)
    apply (t W).symm.injective
    change (t W).symm (t W _) = (t W).symm (a ≫ t U x)
    unfold t
    rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [bendSeam, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_inv,
    Category.id_comp, h, Category.assoc]

/-- Changing the boundary label commutes with the exchange. -/
theorem puncturedExchange_natural (hm : r.IsModular k) (δ : kˣ) {U W : C}
    (a : W ⟶ U) (x : U ⟶ H) :
    puncturedExchange k r hm δ W (a ≫ x) = a ≫ puncturedExchange k r hm δ U x := by
  apply (seamCoordinates k W).injective
  funext j
  rw [seamCoordinates_natural, puncturedExchange_apply, puncturedExchange_apply,
    Linear.comp_smul, ← bendSeam_natural, ← Category.assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp]

/-- The operator on the handle inducing the linked exchange at every
puncture. Naturality supplies its two-sided inverse. -/
def exchangeHandle (hm : r.IsModular k) (δ : kˣ) : Aut H :=
  let s := puncturedExchange k r hm δ H
  Aut.of {
    hom := s (𝟙 H)
    inv := s.symm (𝟙 H)
    hom_inv_id := by
      apply s.injective
      rw [puncturedExchange_natural, LinearEquiv.apply_symm_apply, Category.comp_id]
    inv_hom_id := by
      rw [← puncturedExchange_natural, Category.comp_id, LinearEquiv.apply_symm_apply] }

theorem onBlock_exchangeHandle (hm : r.IsModular k) (δ : kˣ) (U : C) (x : U ⟶ H) :
    x ≫ (exchangeHandle k r hm δ).asIso.hom = puncturedExchange k r hm δ U x := by
  change x ≫ puncturedExchange k r hm δ H (𝟙 _) = _
  rw [← puncturedExchange_natural, Category.comp_id]

/-- Choose a rank and the corresponding linked operators all at once.
No kernel, gluing map or linear equivalence on blocks is supplied. -/
theorem exists_linkedExchange (hm : r.IsModular k) :
    ∃ δ : kˣ, (δ : k) ^ 2 = (∑ i : L, d i ^ 2) ∧
      ∃ s : Aut H, ∀ (U X : C) (x : U ⟶ (Xᘁ : C) ⊗ X) (j : L),
        seamCoordinates k U ((x ≫ handleLeg k X) ≫ s.asIso.hom) j =
          (d j / (δ : k)) • bendSeam k r U j
            (x ▷ P j ≫ TensorCategory.rightCoendPairingTangle X j.rep) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (∑ i : L, d i ^ 2) two_pos
  let δ := Units.mk0 z (show z ≠ 0 from fun e => ribbonGlobalDimension_ne_zero_over k r hm
    (by simpa [e] using hz.symm))
  refine ⟨δ, hz, exchangeHandle k r hm δ, fun U X x j => ?_⟩
  rw [onBlock_exchangeHandle, puncturedExchange_entry]

end CatLib.ModularFunctor
