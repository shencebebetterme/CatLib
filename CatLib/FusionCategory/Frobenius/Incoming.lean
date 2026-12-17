/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:56:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Outgoing

/-! # Bending an incoming strand into the positive input word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

variable {r} {L : C} (v : X ⊗ L ⟶ 𝟙_ C)

def consume (Y : C) : X ⊗ (L ⊗ Y) ⟶ Y :=
  (α_ X L Y).inv ≫ v ▷ Y ≫ (λ_ Y).hom

omit [BraidedCategory C] in
theorem consume_natural (g : Y ⟶ Z) :
    X ◁ L ◁ g ≫ consume v Z = consume v Y ≫ g := by
  unfold consume
  rw [tensor_whiskerLeft_symm,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
    whisker_exchange_assoc,leftUnitor_naturality]
  simp only [Category.assoc]

def bend (f : D ⟶ (L ⊗ Y) ⊗ Z) : X ⊗ D ⟶ Y ⊗ Z :=
  X ◁ (f ≫ (α_ L Y Z).hom) ≫ consume v _

omit [BraidedCategory C] in
theorem bend_tail (f : D ⟶ (L ⊗ Y) ⊗ Z) (g : Z ⟶ E) :
    bend v (f ≫ (L ⊗ Y) ◁ g) = bend v f ≫ Y ◁ g := by
  rw [bend,bend,Category.assoc,tensor_whiskerLeft_assoc,Iso.inv_hom_id,
    Category.comp_id,← Category.assoc f,whiskerLeft_comp,Category.assoc,consume_natural,
    Category.assoc]

def Family.incoming (P : Family r Y) : Family r (L ⊗ Y) where
  holds U V f := P.holds (.pair (.atom X) U) V (bend v f)
  pre {W U V f e} he hf := by
    have h := P.pre ((Framed.refl r (.atom X)).tensor he) hf
    rw [tensorIso_hom,Iso.refl_hom,id_tensorHom] at h
    rw [bend,Category.assoc,whiskerLeft_comp,Category.assoc]
    exact h
  post hf he := by rw [bend_tail]; exact P.post hf he
  scale hc hf := by
    rw [bend,Linear.smul_comp,MonoidalLinear.whiskerLeft_smul,Linear.smul_comp]
    exact P.scale hc hf
  add {U V f} W hf := by
    have h := P.pre (Framed.assoc r (.atom X) U W).symm (P.add W hf)
    convert h using 1
    dsimp only [bend,consume,Word.obj,Iso.symm_hom]
    monoidal
  loop {U V W f} hf := by
    have h := P.loop (P.pre (Framed.assoc r (.atom X) U W) hf)
    rw [bend,whiskerLeft_comp,Category.assoc,← close_left,← close_post]
    convert h using 2
    dsimp only [bend,consume,Word.obj]
    monoidal

def Operator.negative (r : RibbonStructure C) : Operator r L where
  act ⦃_⦄ P := P.incoming v
  map {D E P Q f} h := by
    intro U V u hu
    change Q.holds (.pair (.atom X) U) V (bend v (u ≫ (L ◁ f) ▷ V.obj))
    have h' := h (show P.holds (.pair (.atom X) U) V (bend v u) from hu)
    convert h' using 1
    rw [bend,bend,Category.assoc,← id_tensorHom L f,← tensorHom_id (𝟙 L ⊗ₘ f),
      associator_naturality,id_tensorHom,tensorHom_id,← Category.assoc u,
      whiskerLeft_comp,Category.assoc,consume_natural,Category.assoc]

end CatLib.Frobenius.Alexander
