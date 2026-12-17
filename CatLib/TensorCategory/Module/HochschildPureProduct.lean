/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:00:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildEnveloping

/-! # Multiplying two pure coefficients contracts their dual pairs -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom Functor.Monoidal MonObj
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v l

variable {C E : Type*} [Category* C] [Category* E] [MonoidalCategory C] [MonoidalCategory E]
variable {J : C × Cᴹᵒᵖ ⥤ E} [J.Monoidal] [MonoidalLeftAction E C]
  (r : RegularEnvelopingAction J) {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  {P Q : C × Cᴹᵒᵖ}

/-- Evaluate a generalized element of the canonical algebra on its pure pair. -/
def pureForm (P : C × Cᴹᵒᵖ) (u : J.obj P ⟶ A) : P.1 ⊗ P.2.unmop ⟶ 𝟙_ C :=
  (r.orbit.inv.app P) ≫ h.homEquiv u

/-- Evaluate a product by contracting its two nested pairs. -/
def nestForm (f : P.1 ⊗ P.2.unmop ⟶ 𝟙_ C) (g : Q.1 ⊗ Q.2.unmop ⟶ 𝟙_ C) :
    (P.1 ⊗ Q.1) ⊗ (Q.2.unmop ⊗ P.2.unmop) ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ (P.1 ◁ g) ▷ P.2.unmop ⊗≫ f

theorem homEquiv_pureForm (u : J.obj P ⟶ A) :
    h.homEquiv u = (r.iso P _).hom ≫ (ρ_ P.1).hom ▷ P.2.unmop ≫ pureForm r h P u := by
  rw [← Category.assoc]
  change _ = (r.orbit.hom.app P) ≫ (r.orbit.inv.app P) ≫ h.homEquiv u
  symm
  exact (r.orbit.app P).hom_inv_id_assoc _

/-- The multiplication square on all generalized elements, not just identity coefficients. -/
theorem pureForm_mul (u : J.obj P ⟶ A) (v : J.obj Q ⟶ A) :
    pureForm r h (P ⊗ Q) ((μIso J P Q).inv ≫ (u ⊗ₘ v) ≫ μ[(endAlgebra h).X]) =
      nestForm (pureForm r h P u) (pureForm r h Q v) := by
  let f := pureForm r h P u
  let g := pureForm r h Q v
  let a := (ρ_ P.1).hom ▷ P.2.unmop ≫ f
  let b := (ρ_ Q.1).hom ▷ Q.2.unmop ≫ g
  have prod : h.homEquiv ((u ⊗ₘ v) ≫ μ[(endAlgebra h).X]) =
      (μIso J P Q).hom ⊵ₗ (𝟙_ C) ≫ (r.iso (P ⊗ Q) _).hom ≫
      (sandwichAssoc P Q _).hom ≫ (P.1 ◁ b) ▷ P.2.unmop ≫ a := by
    rw [show μ[(endAlgebra h).X] = composition h h h from rfl,homEquiv_composition,
      homEquiv_pureForm r h u,homEquiv_pureForm r h v]
    change _ ≫ J.obj P ⊴ₗ ((r.iso Q _).hom ≫ b) ≫ (r.iso P _).hom ≫ a = _
    rw [actionHomRight_comp,Category.assoc,← Category.assoc (J.obj P ⊴ₗ b),r.natural_obj,Category.assoc]
    have eq := r.assoc P Q (𝟙_ C) =≫ ((P.1 ◁ b) ▷ P.2.unmop ≫ a)
    simpa only [Category.assoc] using eq
  unfold pureForm
  rw [h.homEquiv_comp]
  change (r.orbit.inv.app (P ⊗ Q)) ≫ (μIso J P Q).inv ⊵ₗ (𝟙_ C) ≫ h.homEquiv _ = _
  rw [prod,← comp_actionHomLeft_assoc,Iso.inv_hom_id,id_actionHomLeft,Category.id_comp]
  change ((ρ_ (P.1 ⊗ Q.1)).inv ▷ _ ≫ (r.iso (P ⊗ Q) _).inv) ≫ (r.iso (P ⊗ Q) _).hom ≫ _ = _
  rw [Category.assoc,Iso.inv_hom_id_assoc]
  change _ ≫ (sandwichAssoc P Q _).hom ≫ (P.1 ◁ b) ▷ P.2.unmop ≫ a = nestForm f g
  dsimp only [a,b,nestForm,sandwichAssoc,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]
  dsimp only [whiskerRightIso, Iso.trans, Iso.symm]
  monoidal

end CatLib.InternalHochschild
