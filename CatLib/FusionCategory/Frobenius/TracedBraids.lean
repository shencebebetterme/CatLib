/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:41:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PartialClosure

/-! # The calculus of partially closed framed braids

Partial closures can be nested. Composition and tensor product are
derived rules, so closing all open strands only needs integrality of
a single framed braid trace and multiplication by integral scalars.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

inductive Traced : (A B : Word C) → (A.obj ⟶ B.obj) → Prop where
  | framed {A B e} : Framed r A B e → Traced A B e.hom
  | loop {A B U f} : Traced (.pair A U) (.pair B U) f → Traced A B (close r f)
  | scale {A B f} {c : ℂ} : IsIntegral ℤ c → Traced A B f → Traced A B (c • f)

namespace Traced
variable {r} {A B D E : Word C}

theorem pre {e : A.obj ≅ B.obj} {g} (h : Framed r A B e) (l : Traced r B D g) :
    Traced r A D (e.hom ≫ g) := by
  induction l generalizing A with
  | framed hl => exact .framed (h.trans hl)
  | @loop B D U f _ ih =>
    rw [← close_pre]
    have ht := ih (h.tensor (Framed.refl r U))
    rw [tensorIso_hom,Iso.refl_hom,tensorHom_id] at ht
    exact .loop ht
  | scale hc _ ih =>
    rw [Linear.comp_smul]
    exact .scale hc (ih h)

theorem post {e : B.obj ≅ D.obj} {f} (h : Traced r A B f) (l : Framed r B D e) :
    Traced r A D (f ≫ e.hom) := by
  induction h generalizing D with
  | framed he => exact .framed (he.trans l)
  | @loop A B U f _ ih =>
    rw [← close_post]
    have ht := ih (l.tensor (Framed.refl r U))
    rw [tensorIso_hom,Iso.refl_hom,tensorHom_id] at ht
    exact .loop ht
  | scale hc _ ih =>
    rw [Linear.smul_comp]
    exact .scale hc (ih l)

theorem whiskerLeft (D : Word C) {f} (h : Traced r A B f) :
    Traced r (.pair D A) (.pair D B) (D.obj ◁ f) := by
  induction h with
  | framed h =>
    have hs := framed ((Framed.refl r D).tensor h)
    rwa [tensorIso_hom,Iso.refl_hom,id_tensorHom] at hs
  | @loop A B U f _ ih =>
    rw [← close_left]
    exact .loop (pre (Framed.assoc r D A U) (ih.post (Framed.assoc r D B U).symm))
  | scale hc _ ih =>
    rw [MonoidalLinear.whiskerLeft_smul]
    exact .scale hc ih

theorem whiskerRight {f} (h : Traced r A B f) (D : Word C) :
    Traced r (.pair A D) (.pair B D) (f ▷ D.obj) := by
  have ht := pre (Framed.braid r D A).symm ((h.whiskerLeft D).post (Framed.braid r D B))
  dsimp only [Iso.symm_hom] at ht
  rwa [braiding_naturality_right,Iso.inv_hom_id_assoc] at ht

theorem comp {f g} (h : Traced r A B f) (l : Traced r B D g) :
    Traced r A D (f ≫ g) := by
  induction l generalizing A with
  | framed he => exact h.post he
  | @loop B D U g _ ih =>
    rw [← close_pre]
    exact .loop (ih (h.whiskerRight U))
  | scale hc _ ih =>
    rw [Linear.comp_smul]
    exact .scale hc (ih h)

theorem tensor {f g} (h : Traced r A B f) (l : Traced r D E g) :
    Traced r (.pair A D) (.pair B E) (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact (h.whiskerRight D).comp (l.whiskerLeft B)

theorem integral (hc : MonochromaticBraidSpectrum ℂ C) {f} (h : Traced r A A f) :
    IsIntegral ℤ (ribbonTrace ℂ r A.obj f) := by
  suffices aux : ∀ {A B : Word C} {f}, Traced r A B f →
      ∀ e : B = A, IsIntegral ℤ (ribbonTrace ℂ r A.obj (f ≫ eqToHom (congrArg Word.obj e))) by
    simpa using aux h rfl
  intro X Y g hg
  induction hg with
  | framed ht =>
    rintro rfl
    simpa using Framed.integral hc ht
  | loop _ ih =>
    rintro rfl
    rw [eqToHom_refl,Category.comp_id,close_trace]
    simpa only [eqToHom_refl,Category.comp_id] using ih rfl
  | scale hc' _ ih =>
    rintro rfl
    rw [Linear.smul_comp,map_smul,smul_eq_mul]
    exact hc'.mul (ih rfl)

end Traced

end CatLib.Frobenius.Alexander
