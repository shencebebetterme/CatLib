/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:05:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.ScalarMonodromy
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Symmetry by an odd power of the braiding -/

@[expose] public section
noncomputable section
namespace CatLib.OddCrossing
open CategoryTheory MonoidalCategory BraidedCategory Category
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Cross the two strands 2n+1 times in the positive direction. -/
def cross (X Y : C) : ℕ → (X ⊗ Y ≅ Y ⊗ X)
  | 0 => β_ X Y
  | n + 1 => (β_ X Y) ≪≫ (β_ Y X) ≪≫ cross X Y n

@[reassoc] theorem natural {X Y U V : C} (f : X ⟶ U) (g : Y ⟶ V) (n : ℕ) :
    (f ⊗ₘ g) ≫ (cross U V n).hom = (cross X Y n).hom ≫ (g ⊗ₘ f) := by
  induction n with
  | zero => exact braiding_naturality f g
  | succ n ih =>
    simp only [cross,Iso.trans_hom,assoc,braiding_naturality_assoc,ih]

@[reassoc] theorem natural_left {X Y : C} (f : X ⟶ Y) (Z : C) (n : ℕ) :
    f ▷ Z ≫ (cross Y Z n).hom = (cross X Z n).hom ≫ Z ◁ f := by
  simpa only [id_tensorHom,tensorHom_id] using natural f (𝟙 Z) n

@[reassoc] theorem natural_right (X : C) {Y Z : C} (f : Y ⟶ Z) (n : ℕ) :
    X ◁ f ≫ (cross X Z n).hom = (cross X Y n).hom ≫ f ▷ X := by
  simpa only [id_tensorHom,tensorHom_id] using natural (𝟙 X) f n

@[reassoc] theorem map {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (X Y : C) (n : ℕ) :
    μ F X Y ≫ F.map (cross X Y n).hom = (cross (F.obj X) (F.obj Y) n).hom ≫ μ F Y X := by
  induction n with
  | zero => exact Functor.LaxBraided.braided (F := F) X Y
  | succ n ih =>
    simp only [cross,Iso.trans_hom,F.map_comp,assoc,Functor.LaxBraided.braided_assoc,ih]

section
variable {k : Type*} [Field k] [Preadditive C] [Linear k C] (n : ℕ)

theorem scalar {X Y : C} {r : kˣ} (h : ScalarMonodromy r X Y) :
    (cross X Y n).hom = (r : k) ^ n • (β_ X Y).hom := by
  change (β_ X Y).hom ≫ (β_ Y X).hom = _ at h
  induction n with
  | zero => simp [cross]
  | succ n ih =>
    rw [cross,Iso.trans_hom,Iso.trans_hom,← assoc,h,Linear.smul_comp,id_comp,ih,smul_smul,pow_succ']

theorem involutive {X Y : C} {r : kˣ} (h : ScalarMonodromy r X Y) (hr : r ^ (2*n+1) = 1) :
    (cross X Y n).hom ≫ (cross Y X n).hom = 𝟙 _ := by
  rw [scalar n h,scalar n h.symm,Linear.smul_comp,Linear.comp_smul]
  change (β_ X Y).hom ≫ (β_ Y X).hom = _ at h
  have t : (r : k) ^ (2*n+1) = 1 := by simpa using congrArg Units.val hr
  rw [pow_succ,two_mul,pow_add] at t
  rw [h,smul_smul,smul_smul,t,one_smul]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

theorem forward {X Y Z : C} {r s : kˣ} (h : ScalarMonodromy r X Y) (j : ScalarMonodromy s X Z) :
    (α_ X Y Z).hom ≫ (cross X (Y ⊗ Z) n).hom ≫ (α_ Y Z X).hom =
      (cross X Y n).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (cross X Z n).hom := by
  rw [scalar n (h.tensor_right j),scalar n h,scalar n j,Units.val_mul,mul_pow,
    MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp,Linear.comp_smul,hexagon_forward,Linear.smul_comp,Linear.comp_smul,
    Linear.comp_smul,smul_smul]

end

/-- Every odd crossing is natural. For symmetry it suffices to check
one hexagon and cancellation of a pair of crossings. -/
@[instance_reducible] def symmetry (n : ℕ)
    (w : ∀ X Y : C, (cross X Y n).hom ≫ (cross Y X n).hom = 𝟙 _)
    (h : ∀ X Y Z : C, (α_ X Y Z).hom ≫ (cross X (Y ⊗ Z) n).hom ≫ (α_ Y Z X).hom =
      (cross X Y n).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (cross X Z n).hom) :
    SymmetricCategory C where
  braiding X Y := cross X Y n
  braiding_naturality_left f Z := natural_left f Z n
  braiding_naturality_right X {_ _} f := natural_right X f n
  symmetry := w
  hexagon_forward := h
  hexagon_reverse X Y Z := by
    apply (cancel_epi ((α_ Z X Y).hom ≫ (cross Z (X ⊗ Y) n).hom ≫ (α_ X Y Z).hom)).mp
    conv_rhs => rw [h]
    simp only [assoc,Iso.hom_inv_id_assoc,reassoc_of% w,← whiskerLeft_comp_assoc,
      ← comp_whiskerRight,w,whiskerLeft_id,id_whiskerRight,
      id_comp,Iso.hom_inv_id]

end CatLib.OddCrossing
