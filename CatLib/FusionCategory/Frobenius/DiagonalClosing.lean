/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:56:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalBending
public import CatLib.FusionCategory.Frobenius.Representing

/-!
# Closing the two exterior factors of the diagonal

The Deligne Hom isomorphism reduces the first equality of §8.2 of
Hexagon 2612.01644v2 to the two trace pairings in the original category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct CategoryTheory.Prod
attribute [local instance] FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe l v
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k E]
    (T : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    (p : PivotalStructure C) {V : C}

local notation "J" => T.tensor.obj
local notation "U" => ((Vᘁ : C) ⊗ V)
local notation "X" => pair k T U
local notation "W" => T.tensor.obj.obj (V, mop V)

/-- The two columns of the trace test, inserted through the monoidal unit
comparison of the exterior product. -/
def test (a b : V ⟶ V) : 𝟙_ E ⟶ X :=
  ε (J) ≫ (J).map (dualTestColumn (diagonalRow a) ×ₘ (diagonalColumn p b).mop)

/-- Bend both endomorphism factors into rows and use the tensor-unit
comparison to get a single functional on the acting object. -/
def closeEquiv (V : C) :
    (pair k T ((Vᘁ : C) ⊗ V) ⟶ 𝟙_ E) ≃ₗ[k]
      ((J).obj (V, mop V) ⟶ (J).obj (V, mop V)) :=
  let U' := (Vᘁ : C) ⊗ V
  ((deligneHom k T V V V V).symm ≪≫ₗ
    TensorProduct.congr
      (rowEquiv k V ≪≫ₗ Linear.homCongr k (dualBlockIso p V).symm (Iso.refl (𝟙_ C)))
      (rowEquiv k V) ≪≫ₗ
    deligneHom k T (U'ᘁ : C) U' (𝟙_ C) (𝟙_ C) ≪≫ₗ
    Linear.homCongr k (Iso.refl (pair k T U')) (εIso (J)).symm).symm

theorem closeEquiv_symm_map (f g : V ⟶ V) :
    (closeEquiv k T p V).symm ((J).map (f ×ₘ g.mop)) =
      (J).map (((dualBlockIso p V).hom ≫ diagonalRow f) ×ₘ (diagonalRow g).mop) ≫ η (J) := by
  rw [← deligneHom_tmul]
  simp only [closeEquiv, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul, rowEquiv_apply]
  rw [deligneHom_tmul]
  change (𝟙 _ ≫ (J).map ((((dualBlockIso p V).hom ≫ diagonalRow f) ≫ 𝟙 _) ×ₘ
    (diagonalRow g).mop)) ≫ η (J) = _
  rw [Category.comp_id, Category.id_comp]

theorem closeEquiv_map (f g : V ⟶ V) :
    closeEquiv k T p V
      ((J).map (((dualBlockIso p V).hom ≫ diagonalRow f) ×ₘ (diagonalRow g).mop) ≫ η (J)) =
    (J).map (f ×ₘ g.mop) := by
  rw [← closeEquiv_symm_map, LinearEquiv.apply_symm_apply]

omit [T.tensor.obj.Monoidal] in
theorem exterior_scalar (V : C) (x y : k) :
    (J).map ((x • 𝟙 V) ×ₘ (y • 𝟙 V).mop) = (x * y) • 𝟙 ((J).obj (V, mop V)) := by
  rw [← deligneHom_tmul, TensorProduct.smul_tmul_smul, map_smul, deligneHom_tmul]
  exact congrArg ((x * y) • ·) ((J).map_id (V, mop V))

variable [IsAlgClosed k] (r : PivotalStructure E)
    (hp : p.IsSpherical)
    (hL : ∀ (Y : C) [Simple Y],
      pivotalDimension k r (T.tensor.obj.obj (Y, 𝟙_ Cᴹᵒᵖ)) = pivotalDimension k p Y)
    (hR : ∀ (Y : C) [Simple Y],
      pivotalDimension k r (T.tensor.obj.obj (𝟙_ C, mop Y)) = pivotalDimension k p Y)

include hp hL hR

theorem test_close_pure (f g a b : V ⟶ V) :
    test k T p a b ≫ (closeEquiv k T p V).symm ((J).map (f ×ₘ g.mop)) =
      comparisonTrace k r.iso W ((J).map (a ×ₘ b.mop) ≫ (J).map (f ×ₘ g.mop)) • 𝟙 (𝟙_ E) := by
  rw [test, closeEquiv_symm_map, Category.assoc, ← Category.assoc ((J).map _),
    ← Functor.map_comp, ← Functor.map_comp]
  change ε (J) ≫ (J).map ((dualTestColumn (diagonalRow a) ≫
    (dualBlockIso p V).hom ≫ diagonalRow f) ×ₘ (diagonalColumn p b ≫ diagonalRow g).mop) ≫
    η (J) = comparisonTrace k r.iso W ((J).map ((a ≫ f) ×ₘ (b ≫ g).mop)) • 𝟙 (𝟙_ E)
  rw [dualTestColumn_diagonalRow_assoc, diagonalColumn_row_trace k p hp,
    diagonalColumn_row_trace k p hp, exterior_scalar, Linear.smul_comp]
  erw [Category.id_comp, Linear.comp_smul, ε_η]
  rw [deligneTrace_map k T p r hL hR,
    comparisonTrace_cyclic k p.iso f, comparisonTrace_cyclic k p.iso g]

/-- The closing identity for every row on the acting object. -/
theorem test_close (R : X ⟶ 𝟙_ E) (a b : V ⟶ V) :
    test k T p a b ≫ R =
      comparisonTrace k r.iso W ((J).map (a ×ₘ b.mop) ≫ closeEquiv k T p V R) • 𝟙 (𝟙_ E) := by
  obtain ⟨z, rfl⟩ := (closeEquiv k T p V).symm.surjective R
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨t, rfl⟩ := (deligneHom k T V V V V).surjective z
  induction t using TensorProduct.inductionOn with
  | tmul f g =>
    rw [deligneHom_tmul]
    exact test_close_pure k T p r hp hL hR f g a b
  | add x y hx hy =>
    simp only [map_add, Preadditive.comp_add, add_smul, hx, hy]

end CatLib.Frobenius.DiagonalObject
