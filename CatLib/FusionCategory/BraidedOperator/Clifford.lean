/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 00:21:29 +08:00
-/
module

public import CatLib.FusionCategory.BraidedOperator.Slide

/-! # Even coefficients of an anticommuting operator -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedOperator
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {V W X Y Z N : C}

@[reassoc] theorem first_nat (s : V ⊗ N ⟶ V ⊗ N) (f : X ⟶ Y) :
    V ◁ f ▷ N ≫ first s Y = first s X ≫ V ◁ f ▷ N := by
  unfold first
  apply (cancel_mono (cross V Y N).hom).mp
  simp only [Category.assoc, cross_right, cross_right_assoc, Iso.inv_hom_id,
    Iso.inv_hom_id_assoc, Category.comp_id, whisker_exchange]

@[reassoc] theorem first_pair (s : V ⊗ N ⟶ V ⊗ N) (W X : C) :
    V ◁ (α_ W X N).inv ≫ first s (W ⊗ X) =
    (cross V W (X ⊗ N)).hom ≫ W ◁ first s X ≫ (cross V W (X ⊗ N)).inv ≫ V ◁ (α_ W X N).inv := by
  apply (cancel_mono (cross V (W ⊗ X) N).hom).mp
  simp only [first, Category.assoc, cross_tensor, cross_tensor_assoc, whiskerLeft_comp,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  rw [← whiskerLeft_comp_assoc W (cross V X N).inv, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
    associator_inv_naturality_right]

omit [BraidedCategory C] in
def onPair (t : X ⊗ N ⟶ X ⊗ N) (W : C) :=
  (α_ W X N).hom ≫ W ◁ t ≫ (α_ W X N).inv

omit [BraidedCategory C] in
def sandwich (t : X ⊗ N ⟶ X ⊗ N) (f : X ⊗ X ⟶ X ⊗ X) :=
  onPair t X ≫ f ▷ N ≫ onPair t X

def Rel (s : V ⊗ N ⟶ V ⊗ N) (t : X ⊗ N ⟶ X ⊗ N) (k : ℂ) :=
  V ◁ t ≫ first s X = k • (first s X ≫ V ◁ t)

variable {s : V ⊗ N ⟶ V ⊗ N} {t : X ⊗ N ⟶ X ⊗ N} {k : ℂ}

theorem Rel.pair (h : Rel s t k) (W : C) : Rel s (onPair t W) k := by
  unfold Rel at *
  unfold onPair
  apply (cancel_epi (V ◁ (α_ W X N).inv)).mp
  rw [Linear.comp_smul, ← Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id_assoc,
    whiskerLeft_comp, Category.assoc, first_pair, first_pair_assoc, cross_last_assoc,
    ← whiskerLeft_comp_assoc, h, MonoidalLinear.whiskerLeft_smul, whiskerLeft_comp,
    Linear.smul_comp, Linear.comp_smul]
  congr 1
  have n : W ◁ V ◁ t ≫ (cross V W (X ⊗ N)).inv =
      (cross V W (X ⊗ N)).inv ≫ V ◁ W ◁ t := by
    rw [← cancel_epi (cross V W (X ⊗ N)).hom, Iso.hom_inv_id_assoc, ← cross_last_assoc,
      Iso.hom_inv_id, Category.comp_id]
  simp only [← whiskerLeft_comp, Iso.inv_hom_id_assoc]
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, ← Category.assoc _ (cross V W _).inv,
    n, Category.assoc]

theorem Rel.sandwich (h : Rel s t k) (hk : k * k = 1) (f : X ⊗ X ⟶ X ⊗ X) :
    Rel s (BraidedOperator.sandwich t f) 1 := by
  have H := h.pair X
  unfold Rel at *
  unfold BraidedOperator.sandwich
  simp only [whiskerLeft_comp, Category.assoc, H, Linear.comp_smul, first_nat_assoc,
    ← Category.assoc (V ◁ onPair t X) (first s (X ⊗ X)), Linear.smul_comp, smul_smul, hk, one_smul]


theorem Rel.reverse (h : Rel s t k) (hk : k * k = 1) :
    let := reverseBraiding C
    Rel t s k := by
  have crossRev : (letI := reverseBraiding C; (cross X V N).hom) = (cross V X N).inv := by
    simp only [cross, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv,
      whiskerRightIso_hom, Iso.symm_inv, Category.assoc]
    rfl
  have fi : (letI := reverseBraiding C; first t V) =
      (cross V X N).inv ≫ V ◁ t ≫ (cross V X N).hom := by
    have e : (letI := reverseBraiding C; cross X V N) = (cross V X N).symm := Iso.ext crossRev
    unfold first
    rw [e]
    rfl
  unfold Rel
  dsimp only
  rw [fi]
  change X ◁ s ≫ (cross V X N).inv ≫ V ◁ t ≫ (cross V X N).hom =
    k • (((cross V X N).inv ≫ V ◁ t ≫ (cross V X N).hom) ≫ X ◁ s)
  have e : first s X ≫ V ◁ t = k • (V ◁ t ≫ first s X) := by
    rw [show V ◁ t ≫ first s X = _ from h, smul_smul, hk, one_smul]
  have a := congrArg (fun u => (cross V X N).inv ≫ u ≫ (cross V X N).hom) e
  simpa only [first, Category.assoc, Linear.smul_comp, Linear.comp_smul, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id] using a

/-- Sandwiching a two-strand operator between two odd insertions
produces an operator with commuting coefficients. -/
theorem comm_sandwich (h : Rel s s (-1)) (f : V ⊗ V ⟶ V ⊗ V) :
    Comm (entry (sandwich s f)) (entry (sandwich s f)) := by
  have a := h.sandwich (by norm_num) f
  have b := a.reverse (by norm_num)
  have w : Rel (sandwich s f) (sandwich s f) 1 := by
    let := reverseBraiding C
    exact (Rel.sandwich b (by norm_num) f).reverse (by norm_num)
  apply comm_entry
  simpa only [Rel, one_smul] using w

end CatLib.BraidedOperator
