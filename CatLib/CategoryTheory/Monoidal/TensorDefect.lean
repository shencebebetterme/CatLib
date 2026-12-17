/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:43:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorCompatibility
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import Mathlib.CategoryTheory.Monoidal.Linear

/-! # Scalar defects of tensor compatibility

For a natural isomorphism `e : F ≅ G`, the two paths in its tensor
square can differ by a scalar. Associativity gives the multiplicative
two-cocycle identity for these scalars on simple tensor products.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

section Defect
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {F G H : C ⥤ D} [F.Monoidal] [G.Monoidal] [H.Monoidal]

/-- The two routes `μ_F ≫ e` and `(e ⊗ e) ≫ μ_G` differ by the factor `a`. -/
def TensorDefect (e : F ≅ G) (X Y : C) (a : kˣ) : Prop :=
  μ F X Y ≫ e.hom.app (X ⊗ Y) = (a : k) • ((e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ G X Y)

namespace TensorDefect
variable {e : F ≅ G} {X Y X' Y' Z : C} {a b c d : kˣ}

/-- The defect depends only on the isomorphism classes `[X]` and `[Y]`. -/
theorem of_iso (h : TensorDefect e X Y a) (u : X' ≅ X) (v : Y' ≅ Y) :
    TensorDefect e X' Y' a := by
  unfold TensorDefect at *
  apply (cancel_mono (G.map (u.hom ⊗ₘ v.hom))).mp
  rw [Category.assoc, ← e.hom.naturality, ← Category.assoc, ← μ_natural, Category.assoc, h,
    Linear.comp_smul, Linear.smul_comp, Category.assoc, ← μ_natural,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, e.hom.naturality, e.hom.naturality]

/-- Two isomorphisms with the same defect yield a tensor-compatible comparison. -/
theorem cancel {f : F ≅ H} (h : TensorDefect e X Y a) (j : TensorDefect f X Y a) :
    μ G X Y ≫ (e.symm ≪≫ f).hom.app (X ⊗ Y) =
      ((e.symm ≪≫ f).hom.app X ⊗ₘ (e.symm ≪≫ f).hom.app Y) ≫ μ H X Y := by
  unfold TensorDefect at h j
  apply (cancel_epi (e.hom.app X ⊗ₘ e.hom.app Y)).mp
  apply (smul_right_injective _ a.ne_zero)
  dsimp only
  rw [← Category.assoc, ← Linear.smul_comp, ← h]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app_assoc, j]

variable [MonoidalPreadditive D] [MonoidalLinear k D]

private theorem scale_right {U V W L M : D} (r : k) (f : U ⟶ V) (g : V ⟶ W) (h : L ⟶ M) :
    (r • (f ≫ g) ⊗ₘ h) = r • ((f ⊗ₘ h) ≫ g ▷ M) := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

private theorem scale_left {U V W L M : D} (r : k) (f : U ⟶ V) (g : V ⟶ W) (h : L ⟶ M) :
    (h ⊗ₘ r • (f ≫ g)) = r • ((h ⊗ₘ f) ≫ M ◁ g) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- Associativity gives `a(X,Y) a(XY,Z) = a(Y,Z) a(X,YZ)` as soon as
the four comparison squares are scalar and the triple product is nonzero. -/
theorem cocycle (h₁ : TensorDefect e X Y a) (h₂ : TensorDefect e (X ⊗ Y) Z b)
    (h₃ : TensorDefect e Y Z c) (h₄ : TensorDefect e X (Y ⊗ Z) d)
    (nz : 𝟙 (G.obj (X ⊗ Y ⊗ Z)) ≠ 0) : a * b = c * d := by
  unfold TensorDefect at *
  have h := Functor.LaxMonoidal.associativity_assoc F X Y Z (e.hom.app (X ⊗ Y ⊗ Z))
  rw [e.hom.naturality, ← Category.assoc (μ F (X ⊗ Y) Z), h₂, h₄,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
    Category.assoc, ← tensorHom_id, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.id_comp, h₁, h₃] at h
  rw [scale_right, scale_left, Linear.smul_comp, Linear.smul_comp, Linear.comp_smul,
    smul_smul, smul_smul, Category.assoc, Functor.LaxMonoidal.associativity G,
    associator_naturality_assoc, Category.assoc] at h
  let t := (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
    (e.hom.app X ⊗ₘ (e.hom.app Y ⊗ₘ e.hom.app Z)) ≫ G.obj X ◁ μ G Y Z ≫ μ G X (Y ⊗ Z)
  have nt : t ≠ 0 := fun z => nz (by simpa only [z, Limits.comp_zero] using (IsIso.inv_hom_id t).symm)
  apply Units.ext
  apply smul_left_injective k nt
  simpa only [Units.val_mul, t, mul_comm] using h

/-- Rescaling components by `u` multiplies the defect by `u(XY)/(u(X)u(Y))`. -/
theorem rescale {f : F ≅ G} (h : TensorDefect e X Y a)
    (x : f.hom.app X = (b : k) • e.hom.app X) (y : f.hom.app Y = (c : k) • e.hom.app Y)
    (z : f.hom.app (X ⊗ Y) = (d : k) • e.hom.app (X ⊗ Y)) :
    TensorDefect f X Y (a * d / (b * c)) := by
  unfold TensorDefect at *
  rw [x,y,z,Linear.comp_smul,h]
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, ← mul_assoc, ← Units.val_mul]
  rw [mul_assoc (_ / _), mul_comm c b, div_mul_cancel, mul_comm d]

end TensorDefect
end Defect

/-- In a semisimple source, testing the tensor square on simple pairs
`(Xᵢ,Xⱼ)` suffices for a natural isomorphism to be monoidal. -/
theorem isMonoidal_of_simple_pairs {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive D]
    (ss : ∀ X : C, IsFiniteSemisimple X)
    {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] [F.Additive] (e : F ≅ G)
    (h : ∀ i j : SimpleClass C, μ F i.rep j.rep ≫ e.hom.app (i.rep ⊗ j.rep) =
      (e.hom.app i.rep ⊗ₘ e.hom.app j.rep) ≫ μ G i.rep j.rep) : e.hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro X Y
  apply Semisimple.map_ext_simple (F ⋙ tensorRight (F.obj Y)) (ss X)
  intro i a
  apply Semisimple.map_ext_simple (F ⋙ tensorLeft (F.obj i.rep)) (ss Y)
  intro j b
  change F.obj i.rep ◁ F.map b ≫ F.map a ▷ F.obj Y ≫ _ =
    F.obj i.rep ◁ F.map b ≫ F.map a ▷ F.obj Y ≫ _
  rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc, μ_natural_assoc, e.hom.naturality,
    ← Category.assoc, h i j, Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, e.hom.naturality, e.hom.naturality]

end CatLib
