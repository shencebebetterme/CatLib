/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:33:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SuperReduction

/-! # Strong monoidality of the reduction functor

All the structure maps are computed on homogeneous vectors. The
associativity of three odd factors was proved separately using the
hexagon, so the verification here treats all parities uniformly.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace SuperFrame.Reduction
open OddLine Functor.LaxMonoidal Functor.Monoidal ModuleCat.MonoidalCategory
open scoped TensorProduct
variable {k : Type*} [Field k] {K : Type w} [Field K] [Algebra k K]
    {A C : Type*} [Category* A] [Category* C]
    [MonoidalCategory C] [Preadditive C] [SymmetricCategory C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] {F : A ⥤ C}
    (D : SuperFrame.Reduction k F K) {X Y Z : A} {a b c : Bool}
variable [CharZero k] [MonoidalCategory A] [F.Monoidal]

/-- The unit line in the reduced space. -/
def unitIso : 𝟙_ (ModuleCat K) ≅ D.functor.obj (𝟙_ A) :=
  ((D.P _).unitEquiv D.u D.t (εIso F)).toModuleIso

/-- Reduction of the tensorator in the product frame. -/
def tensorIso (X Y : A) : D.functor.obj X ⊗ D.functor.obj Y ≅ D.functor.obj (X ⊗ Y) :=
  ((D.P X).tensorEquiv D.u (D.P Y) D.t (D.P _) (μIso F X Y)).toModuleIso

theorem unitIso_one : D.unitIso.hom 1 = D.vector (a := false) (ε F) :=
  (D.P _).unitEquiv_one D.u D.t (εIso F)

theorem tensorIso_vector (x : line D.L a ⟶ F.obj X) (y : line D.L b ⟶ F.obj Y) :
    (D.tensorIso X Y).hom (D.vector x ⊗ₜ[K] D.vector y) =
      D.vector ((D.u.mulIso a b).inv ≫ (x ⊗ₘ y) ≫ μ F X Y) :=
  (D.P X).tensorEquiv_coords D.u (D.P Y) D.t (D.P _) (μIso F X Y) x y

theorem tensorIso_assoc (X Y Z : A) :
    (D.tensorIso X Y).hom ▷ D.functor.obj Z ≫ (D.tensorIso (X ⊗ Y) Z).hom ≫
        D.functor.map (α_ X Y Z).hom =
      (α_ (D.functor.obj X) (D.functor.obj Y) (D.functor.obj Z)).hom ≫
        D.functor.obj X ◁ (D.tensorIso Y Z).hom ≫ (D.tensorIso X (Y ⊗ Z)).hom := by
  apply D.ext_triple
  intro a b c x y z
  have wk : (D.functor.obj X ◁ (D.tensorIso Y Z).hom)
      (D.vector x ⊗ₜ[K] (D.vector y ⊗ₜ[K] D.vector z)) =
      D.vector x ⊗ₜ[K] (D.tensorIso Y Z).hom (D.vector y ⊗ₜ[K] D.vector z) := rfl
  simp only [ModuleCat.comp_apply,whiskerRight_apply,wk,associator_hom_apply,
    tensorIso_vector,map_vector]
  rw [← whiskerRight_comp_tensorHom, ← tensorHom_comp_whiskerRight,
    ← whiskerLeft_comp_tensorHom, ← tensorHom_comp_whiskerLeft]
  simp only [Category.assoc,Functor.LaxMonoidal.associativity,associator_naturality_assoc]
  rw [← Category.assoc _ (α_ _ _ _).hom, ← Category.assoc, D.u.mulIso_assoc]
  simp only [Category.assoc]
  exact D.vector_cast (Bool.xor_assoc a b c) _

theorem unitIso_left (X : A) :
    (λ_ (D.functor.obj X)).hom = D.unitIso.hom ▷ D.functor.obj X ≫
      (D.tensorIso (𝟙_ A) X).hom ≫ D.functor.map (λ_ X).hom := by
  apply (cancel_epi (λ_ (D.functor.obj X)).inv).mp
  rw [Iso.inv_hom_id]
  apply D.ext_vector
  intro a x
  simp only [ModuleCat.id_apply,ModuleCat.comp_apply,leftUnitor_inv_apply,whiskerRight_apply,
    unitIso_one,tensorIso_vector,map_vector]
  rw [tensorHom_def', Category.assoc, Category.assoc, Category.assoc,
    ← Functor.LaxMonoidal.left_unitality, show line D.L false ◁ x ≫ (λ_ _).hom =
      (λ_ _).hom ≫ x from leftUnitor_naturality x]
  cases a <;> simp [mulIso, line]

theorem unitIso_right (X : A) :
    (ρ_ (D.functor.obj X)).hom = D.functor.obj X ◁ D.unitIso.hom ≫
      (D.tensorIso X (𝟙_ A)).hom ≫ D.functor.map (ρ_ X).hom := by
  apply (cancel_epi (ρ_ (D.functor.obj X)).inv).mp
  rw [Iso.inv_hom_id]
  apply D.ext_vector
  intro a x
  simp only [ModuleCat.id_apply,ModuleCat.comp_apply,rightUnitor_inv_apply,whiskerLeft_apply,
    unitIso_one,tensorIso_vector,map_vector]
  rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, Category.assoc,
    ← Functor.LaxMonoidal.right_unitality, show x ▷ line D.L false ≫ (ρ_ _).hom =
      (ρ_ _).hom ≫ x from rightUnitor_naturality x]
  cases a <;> simp [mulIso,line,unitors_inv_equal]

instance monoidal : D.functor.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := D.unitIso
  μIso := D.tensorIso
  μIso_hom_natural_left := by
    intro X Y f Z
    apply D.ext_tensor
    intro a b x y
    simp only [ModuleCat.comp_apply,whiskerRight_apply,tensorIso_vector,map_vector]
    rw [← tensorHom_comp_whiskerRight, Category.assoc, μ_natural_left,Category.assoc,
      Category.assoc]
  μIso_hom_natural_right := by
    intro X Y Z f
    apply D.ext_tensor
    intro a b x y
    simp only [ModuleCat.comp_apply,whiskerLeft_apply,tensorIso_vector,map_vector]
    rw [← tensorHom_comp_whiskerLeft, Category.assoc, μ_natural_right,Category.assoc,
      Category.assoc]
  associativity := D.tensorIso_assoc
  left_unitality := D.unitIso_left
  right_unitality := D.unitIso_right }

theorem tensor_vector (x : line D.L a ⟶ F.obj X) (y : line D.L b ⟶ F.obj Y) :
    μ D.functor X Y (D.vector x ⊗ₜ[K] D.vector y) =
      D.vector ((D.u.mulIso a b).inv ≫ (x ⊗ₘ y) ≫ μ F X Y) :=
  D.tensorIso_vector x y

theorem unit_one : ε D.functor 1 = D.vector (a := false) (ε F) :=
  D.unitIso_one

end SuperFrame.Reduction
end CatLib
