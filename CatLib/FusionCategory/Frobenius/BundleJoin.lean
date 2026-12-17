/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:52:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SlotBundles

/-! # A join between separate diagrams has no denominator -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]
    {T : Type} [Fintype T] {W X Y U Z : C}

def glue (f : W ⟶ X ⊗ Z) (g : Z ⊗ Y ⟶ U) : W ⊗ Y ⟶ X ⊗ U :=
  (f ⊗ₘ 𝟙 Y) ≫ (α_ X Z Y).hom ≫ (𝟙 X ⊗ₘ g)

def openOut (f : W ⟶ X ⊗ Z) (c : 𝟙_ C ⟶ W) (r : X ⟶ 𝟙_ C) : 𝟙_ C ⟶ Z :=
  c ≫ f ≫ (r ⊗ₘ 𝟙 Z) ≫ (λ_ Z).hom

def openIn (g : Z ⊗ Y ⟶ U) (d : 𝟙_ C ⟶ Y) (s : U ⟶ 𝟙_ C) : Z ⟶ 𝟙_ C :=
  (ρ_ Z).inv ≫ (𝟙 Z ⊗ₘ d) ≫ g ≫ s

variable (f : W ⟶ X ⊗ Z) (g : Z ⊗ Y ⟶ U)
    (c : 𝟙_ C ⟶ W) (d : 𝟙_ C ⟶ Y) (r : X ⟶ 𝟙_ C) (s : U ⟶ 𝟙_ C)

theorem openOut_row (q : Z ⟶ 𝟙_ C) :
    openOut f c r ≫ q = c ≫ f ≫ (r ⊗ₘ q) ≫ (λ_ (𝟙_ C)).hom := by
  simp only [openOut,Category.assoc,← leftUnitor_naturality q,tensorHom_id,
    ← tensorHom_def_assoc]

theorem col_openIn (q : 𝟙_ C ⟶ Z) :
    q ≫ openIn g d s = (λ_ (𝟙_ C)).inv ≫ (q ⊗ₘ d) ≫ g ≫ s := by
  rw [openIn,rightUnitor_inv_naturality_assoc,id_tensorHom,← tensorHom_def_assoc,
    unitors_inv_equal]

theorem glue_close :
    ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ d)) ≫ glue f g ≫ (r ⊗ₘ s) ≫ (λ_ (𝟙_ C)).hom =
      openOut f c r ≫ openIn g d s := by
  simp only [glue,Category.assoc,tensorHom_comp_tensorHom_assoc,Category.comp_id,Category.id_comp]
  rw [tensorHom_def (c ≫ f) d,tensorHom_def r (g ≫ s),Category.assoc,Category.assoc,
    associator_naturality_right_assoc,whisker_exchange_assoc r (Z ◁ d),
    ← associator_naturality_left_assoc]
  rw [leftUnitor_naturality, leftUnitor_naturality_assoc,unitors_inv_equal,
    ← rightUnitor_inv_naturality_assoc]
  unfold openOut openIn
  monoidal

theorem glue_sum (col : T → (𝟙_ C ⟶ Z)) (row : T → (Z ⟶ 𝟙_ C))
    (total : ∀ a : 𝟙_ C ⟶ Z, a ≫ (∑ i, row i ≫ col i) = a)
    (a b : T → k)
    (ha : ∀ i, c ≫ f ≫ (r ⊗ₘ row i) ≫ (λ_ (𝟙_ C)).hom = a i • 𝟙 (𝟙_ C))
    (hb : ∀ i, ((λ_ (𝟙_ C)).inv ≫ (col i ⊗ₘ d)) ≫ g ≫ s = b i • 𝟙 (𝟙_ C)) :
    ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ d)) ≫ glue f g ≫ (r ⊗ₘ s) ≫ (λ_ (𝟙_ C)).hom =
      (∑ i, a i * b i) • 𝟙 (𝟙_ C) := by
  rw [glue_close,← total (openOut f c r),Preadditive.comp_sum,Preadditive.sum_comp,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Category.assoc,Category.assoc (openOut f c r ≫ _),openOut_row,col_openIn,
    ← Category.assoc (λ_ (𝟙_ C)).inv,ha,hb,Linear.smul_comp,Category.id_comp,mul_smul]

end CatLib.Frobenius.Contraction
