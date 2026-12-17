/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:05:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.BlockMoritaProduct
public import CatLib.CategoryTheory.Abelian.SeparatedEquivalence


/-! # Tensor comparison for the sum of orthogonal blocks -/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory Limits MonoidalCategory MonoidalPreadditive
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- If both mixed products vanish, the tensor product of two biproducts
is canonically the sum of their diagonal products. -/
def orthogonalTensorIso (A B X Y : C) (h : IsZero (A ⊗ Y)) (g : IsZero (B ⊗ X)) :
    (A ⊞ B) ⊗ (X ⊞ Y) ≅ (A ⊗ X) ⊞ (B ⊗ Y) where
  hom := biprod.lift (biprod.fst ⊗ₘ biprod.fst) (biprod.snd ⊗ₘ biprod.snd)
  inv := biprod.desc (biprod.inl ⊗ₘ biprod.inl) (biprod.inr ⊗ₘ biprod.inr)
  inv_hom_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
  hom_inv_id := by
    have vanish (A' B' T : C) (z : IsZero T) (f : A' ⟶ T) (g : T ⟶ B') : f ≫ g = 0 := by
      rw [z.eq_zero_of_src g, comp_zero]
    have h₁ := vanish _ _ _ h ((biprod.fst : A ⊞ B ⟶ A) ⊗ₘ (biprod.snd : X ⊞ Y ⟶ Y))
      (biprod.inl ⊗ₘ biprod.inr : A ⊗ Y ⟶ (A ⊞ B) ⊗ (X ⊞ Y))
    have h₂ := vanish _ _ _ g ((biprod.snd : A ⊞ B ⟶ B) ⊗ₘ (biprod.fst : X ⊞ Y ⟶ X))
      (biprod.inr ⊗ₘ biprod.inl : B ⊗ X ⟶ (A ⊞ B) ⊗ (X ⊞ Y))
    rw [tensorHom_comp_tensorHom] at h₁ h₂
    have eq := congrArg₂ (fun f g => f ⊗ₘ g) (biprod.total (X := A) (Y := B)) (biprod.total (X := X) (Y := Y))
    simpa only [biprod.lift_desc, tensorHom_comp_tensorHom, add_tensor, tensor_add, h₁, h₂,
      add_zero, zero_add, id_tensorHom_id] using eq

variable {U V : C} (e : 𝟙_ C ≅ U ⊞ V)

/-- The first unit summand of a binary decomposition. -/
def leftUnitRetract : Retract U (𝟙_ C) :=
  ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩

/-- The second unit summand of a binary decomposition. -/
def rightUnitRetract : Retract V (𝟙_ C) :=
  ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩

omit [Abelian C] [MonoidalPreadditive C] in
private theorem row_projector {W T : C} (q : Retract W (𝟙_ C)) [IsIso (q.i ▷ T)] :
    q.r ▷ T ≫ q.i ▷ T = 𝟙 _ := by
  apply (cancel_epi (q.i ▷ T)).mp
  rw [← Category.assoc, ← comp_whiskerRight, q.retract, id_whiskerRight, Category.id_comp,
    Category.comp_id]

omit [Abelian C] [MonoidalPreadditive C] in
private theorem column_projector {W T : C} (q : Retract W (𝟙_ C)) [IsIso (T ◁ q.i)] :
    T ◁ q.r ≫ T ◁ q.i = 𝟙 _ := by
  apply (cancel_epi (T ◁ q.i)).mp
  rw [← Category.assoc, ← whiskerLeft_comp, q.retract, whiskerLeft_id, Category.id_comp,
    Category.comp_id]

omit [Abelian C] [MonoidalPreadditive C] in
private theorem unit_left_projection {W M T : C} (q : Retract W (𝟙_ C)) [IsIso (q.i ▷ T)] (f : M ⟶ T) :
    (q.r ⊗ₘ f) ≫ q.i ▷ T ≫ (λ_ T).hom = (λ_ M).hom ≫ f := by
  rw [tensorHom_def', Category.assoc, reassoc_of% (row_projector (T := T) q),
    leftUnitor_naturality]

omit [Abelian C] [MonoidalPreadditive C] in
private theorem unit_right_projection {W M T : C} (q : Retract W (𝟙_ C)) [IsIso (T ◁ q.i)] (f : M ⟶ T) :
    (f ⊗ₘ q.r) ≫ T ◁ q.i ≫ (ρ_ T).hom = (ρ_ M).hom ≫ f := by
  rw [tensorHom_def, Category.assoc, reassoc_of% (column_projector (T := T) q),
    rightUnitor_naturality]

section Product

variable (k : Type*) [Field k] {D : Type*} [Category* D] [FiniteMultitensorCategory k D]
    {A B : D} (b : 𝟙_ D ≅ A ⊞ B)
local notation "u" => leftUnitRetract b
local notation "v" => rightUnitRetract b
local notation "P" => Block u u × Block v v
local notation "F" => ModuleDirectSum.sumFunctor (block u u) (block v v)
attribute [local instance] diagonalMonoidal

/-- The canonical biproduct functor on a pair of orthogonal diagonal blocks is strong
monoidal. Its tensorator is the pair of diagonal tensor projections. -/
@[instance_reducible] def orthogonalSumMonoidal
    (h : ∀ (X : Block u u) (Y : Block v v), IsZero (X.obj ⊗ Y.obj) ∧ IsZero (Y.obj ⊗ X.obj)) :
    letI := diagonalMonoidal k u
    letI := diagonalMonoidal k v
    (F).Monoidal := by
  letI := diagonalMonoidal k u
  letI := diagonalMonoidal k v
  let diag (A B X Y : D) : (A ⊞ B) ⊗ (X ⊞ Y) ⟶ (A ⊗ X) ⊞ (B ⊗ Y) :=
    biprod.lift (biprod.fst ⊗ₘ biprod.fst) (biprod.snd ⊗ₘ biprod.snd)
  let m (X Y : P) := orthogonalTensorIso X.1.obj X.2.obj Y.1.obj Y.2.obj
    (h X.1 Y.2).1 (h Y.1 X.2).2
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := b
    μIso := m
    μIso_hom_natural_left := by
      intro X Y f Z
      change biprod.map f.1.hom f.2.hom ▷ (Z.1.obj ⊞ Z.2.obj) ≫ diag Y.1.obj Y.2.obj Z.1.obj Z.2.obj =
        diag X.1.obj X.2.obj Z.1.obj Z.2.obj ≫ biprod.map (f.1.hom ▷ Z.1.obj) (f.2.hom ▷ Z.2.obj)
      apply biprod.hom_ext <;> simp [diag, whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight]
    μIso_hom_natural_right := by
      intro X Y Z f
      change (Z.1.obj ⊞ Z.2.obj) ◁ biprod.map f.1.hom f.2.hom ≫ diag Z.1.obj Z.2.obj Y.1.obj Y.2.obj =
        diag Z.1.obj Z.2.obj X.1.obj X.2.obj ≫ biprod.map (Z.1.obj ◁ f.1.hom) (Z.2.obj ◁ f.2.hom)
      apply biprod.hom_ext <;> simp [diag, whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft]
    associativity := by
      intro X Y Z
      change diag X.1.obj X.2.obj Y.1.obj Y.2.obj ▷ (Z.1.obj ⊞ Z.2.obj) ≫
        diag (X.1.obj ⊗ Y.1.obj) (X.2.obj ⊗ Y.2.obj) Z.1.obj Z.2.obj ≫
        biprod.map (α_ X.1.obj Y.1.obj Z.1.obj).hom (α_ X.2.obj Y.2.obj Z.2.obj).hom =
        (α_ (X.1.obj ⊞ X.2.obj) (Y.1.obj ⊞ Y.2.obj) (Z.1.obj ⊞ Z.2.obj)).hom ≫
        (X.1.obj ⊞ X.2.obj) ◁ diag Y.1.obj Y.2.obj Z.1.obj Z.2.obj ≫
        diag X.1.obj X.2.obj (Y.1.obj ⊗ Z.1.obj) (Y.2.obj ⊗ Z.2.obj)
      apply biprod.hom_ext <;> simp [diag, whiskerRight_comp_tensorHom_assoc,
        whiskerLeft_comp_tensorHom]
    left_unitality := by
      intro X
      let : IsIso ((u).i ▷ X.1.obj) := X.1.property.1
      let : IsIso ((v).i ▷ X.2.obj) := X.2.property.1
      change (λ_ (X.1.obj ⊞ X.2.obj)).hom = b.hom ▷ (X.1.obj ⊞ X.2.obj) ≫
        diag A B X.1.obj X.2.obj ≫ biprod.map ((u).i ▷ X.1.obj ≫ (λ_ X.1.obj).hom)
          ((v).i ▷ X.2.obj ≫ (λ_ X.2.obj).hom)
      apply biprod.hom_ext
      · simpa [diag, leftUnitRetract, rightUnitRetract, whiskerRight_comp_tensorHom_assoc] using
          (unit_left_projection u (biprod.fst : X.1.obj ⊞ X.2.obj ⟶ X.1.obj)).symm
      · simpa [diag, leftUnitRetract, rightUnitRetract, whiskerRight_comp_tensorHom_assoc] using
          (unit_left_projection v (biprod.snd : X.1.obj ⊞ X.2.obj ⟶ X.2.obj)).symm
    right_unitality := by
      intro X
      let : IsIso (X.1.obj ◁ (u).i) := X.1.property.2
      let : IsIso (X.2.obj ◁ (v).i) := X.2.property.2
      change (ρ_ (X.1.obj ⊞ X.2.obj)).hom = (X.1.obj ⊞ X.2.obj) ◁ b.hom ≫
        diag X.1.obj X.2.obj A B ≫ biprod.map (X.1.obj ◁ (u).i ≫ (ρ_ X.1.obj).hom)
          (X.2.obj ◁ (v).i ≫ (ρ_ X.2.obj).hom)
      apply biprod.hom_ext
      · simpa [diag, leftUnitRetract, rightUnitRetract, whiskerLeft_comp_tensorHom_assoc] using
          (unit_right_projection u (biprod.fst : X.1.obj ⊞ X.2.obj ⟶ X.1.obj)).symm
      · simpa [diag, leftUnitRetract, rightUnitRetract, whiskerLeft_comp_tensorHom_assoc] using
          (unit_right_projection v (biprod.snd : X.1.obj ⊞ X.2.obj ⟶ X.2.obj)).symm }

end Product
end CatLib.BlockMorita
