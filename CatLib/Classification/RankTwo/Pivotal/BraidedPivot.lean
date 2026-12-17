/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.TensorCategory.Braided.Fusion

public import CatLib.Classification.RankTwo.SphericalCover.Unit

public import CatLib.Classification.RankTwo.Classification
public import CatLib.TensorCategory.Sphericalization.SphericalDescent
public import CatLib.TensorCategory.Sphericalization.SphericalUnit

/-! # Extending the braided rank-two twist

Ostrik, *Fusion categories of rank 2*, Corollary 2.2.
The simple-channel identities extend to a pivot on the whole category.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section

namespace CatLib.RankTwo
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.MonoidalCategory CatLib
private def scalarAut {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] (a : ℂˣ) (X : C) : X ≅ X where
  hom := (a : ℂ) • 𝟙 X
  inv := ((a⁻¹ : ℂˣ) : ℂ) • 𝟙 X
  hom_inv_id := by simp [Linear.comp_smul,smul_smul]
  inv_hom_id := by simp [Linear.comp_smul,smul_smul]

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- A scalar balancing rule on every simple channel suffices to construct a
pivotal structure on an arbitrary braided complex fusion category. -/
theorem pivotal_of_simple_balancing (z : SimpleClass C → ℂˣ)
    (channels : ∀ i j k : SimpleClass C, ∀ f : k.rep ⟶ i.rep ⊗ j.rep,
      (z k : ℂ) • f = ((z i : ℂ)*(z j : ℂ)) • (f ≫ (doubleBraiding i.rep j.rep).hom)) :
    Nonempty (PivotalStructure C) := by
  obtain ⟨t,ht⟩ := exists_natIso_extending_simples ℂ (F := 𝟭 C) (fun i : SimpleClass C => scalarAut (z i) i.rep)
  let p := t ≪≫ drinfeldNatIso C
  refine ⟨pivotal_of_tensor_simples p (fun i j => ?_)⟩
  have twist : t.hom.app (i.rep ⊗ j.rep) = ((z i : ℂ)*(z j : ℂ)) • (doubleBraiding i.rep j.rep).hom := by
    apply hom_ext_from_simple ℂ
    intro k f
    have nat := t.hom.naturality f
    change f ≫ t.hom.app (i.rep ⊗ j.rep) = t.hom.app k.rep ≫ f at nat
    rw [nat,ht]
    simpa [scalarAut, Linear.smul_comp,Linear.comp_smul] using channels i j k f
  change t.hom.app (i.rep ⊗ j.rep) ≫ (drinfeldIso (i.rep ⊗ j.rep)).hom =
    ((t.hom.app i.rep ≫ (drinfeldIso i.rep).hom) ⊗ₘ (t.hom.app j.rep ≫ (drinfeldIso j.rep).hom)) ≫ (doubleDualTensor i.rep j.rep).hom
  rw [twist, Linear.smul_comp,drinfeldIso_tensor,ht,ht]
  simp [scalarAut,tensorHom_def,Linear.smul_comp, Linear.comp_smul,smul_smul,mul_comm]

private theorem doubleBraiding_unit_rep_left (Y : C) :
    (doubleBraiding (fusionUnitClass ℂ).rep Y).hom = 𝟙 _ := by
  apply (cancel_epi ((fusionUnitClassRepIso ℂ).inv ▷ Y)).mp
  simp [doubleBraiding]

private theorem doubleBraiding_unit_rep_right (Y : C) :
    (doubleBraiding Y (fusionUnitClass ℂ).rep).hom = 𝟙 _ := by
  apply (cancel_epi (Y ◁ (fusionUnitClassRepIso ℂ).inv)).mp
  simp [doubleBraiding]


/-- If the double braiding on the nonunit channel is scalar with value c and
on the vacuum channel with value c², then the simple twist values 1 and c⁻¹
give a pivotal structure. -/
theorem Presentation.pivotal_of_braided_channels (P : Presentation ℂ C) (c : ℂˣ)
    (unit_channel : ∀ f : (fusionUnitClass ℂ).rep ⟶ P.x.rep ⊗ P.x.rep,
      f ≫ (doubleBraiding P.x.rep P.x.rep).hom = (c : ℂ)^2 • f)
    (nonunit_channel : ∀ f : P.x.rep ⟶ P.x.rep ⊗ P.x.rep,
      f ≫ (doubleBraiding P.x.rep P.x.rep).hom = (c : ℂ) • f) :
    Nonempty (PivotalStructure C) := by
  classical
  let u := fusionUnitClass (C := C) ℂ
  let z (i : SimpleClass C) : ℂˣ := if i = u then 1 else c⁻¹
  have zu : z u = 1 := by simp [z]
  have zx : z P.x = c⁻¹ := by simp [z,u,P.ne_unit]
  apply pivotal_of_simple_balancing z
  intro i j k f
  by_cases hf : f = 0
  · simp [hf]
  rcases P.labels i with rfl | rfl
  · have hj : k = j := SimpleClass.eq_of_nonzero_to_iso_rep (whiskerRightIso (fusionUnitClassRepIso ℂ) j.rep ≪≫ λ_ j.rep) f hf
    subst k
    rw [doubleBraiding_unit_rep_left,Category.comp_id,zu]
    simp
  rcases P.labels j with rfl | rfl
  · have hj : k = P.x := SimpleClass.eq_of_nonzero_to_iso_rep (whiskerLeftIso P.x.rep (fusionUnitClassRepIso ℂ) ≪≫ ρ_ _) f hf
    subst k
    rw [doubleBraiding_unit_rep_right,Category.comp_id,zu]
    simp
  rcases P.labels k with rfl | rfl
  · rw [unit_channel f,zx,zu,smul_smul]
    simp [pow_two, mul_mul_mul_comm]
  · rw [nonunit_channel f,zx,smul_smul]
    simp

end CatLib.RankTwo
