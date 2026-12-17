/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:12:55 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Weak.Balanced
public import CatLib.CategoryTheory.Monoidal.SeparableFrobenius

/-! # Coherence of the splitting of a balanced tensor product

As in EGNO Exercise 7.23.12, insert the two legs of the normalized
Frobenius tensor between adjacent modules. Inserting it twice gives
the two sides of coassociativity. The two insertions commute because
the actions on the middle bimodule commute.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable {k R : Type w} [Field k] [Ring R] [Algebra k R] {C : Type*} [Category* C]
    [MonoidalCategory C] {F : C ⥤ ModuleCat.{w} k} [F.LaxMonoidal]

namespace BimoduleTensor

variable (B : BimoduleTensor R F) (s : FrobeniusSystem k R)
    {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z)

theorem mul_assoc :
    (F.map (α_ X Y Z).hom).hom (fiberMul F (fiberMul F x y) z) =
      fiberMul F x (fiberMul F y z) :=
  congrArg (fun t => ModuleCat.Hom.hom t ((x ⊗ₜ[k] y) ⊗ₜ[k] z))
    (Functor.LaxMonoidal.associativity F X Y Z)

theorem mul_assoc_inv :
    (F.map (α_ X Y Z).inv).hom (fiberMul F x (fiberMul F y z)) =
      fiberMul F (fiberMul F x y) z :=
  congrArg (fun t => ModuleCat.Hom.hom t (x ⊗ₜ[k] (y ⊗ₜ[k] z)))
    (Functor.LaxMonoidal.associativity_inv F X Y Z)

theorem split_natural {X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    B.split s X Y ≫ (F.map f ⊗ₘ F.map g) = F.map (f ⊗ₘ g) ≫ B.split s X' Y' := by
  apply ModuleCat.hom_ext
  apply B.hom_ext
  intro x y
  change TensorProduct.map (F.map f).hom (F.map g).hom ((B.split s X Y).hom (fiberMul F x y)) =
    (B.split s X' Y').hom ((F.map (f ⊗ₘ g)).hom (fiberMul F x y))
  have eq : (F.map (f ⊗ₘ g)).hom (fiberMul F x y) =
      fiberMul F ((F.map f).hom x) ((F.map g).hom y) :=
    congrArg (fun t => ModuleCat.Hom.hom t (x ⊗ₜ[k] y)) (μ_natural F f g).symm
  rw [eq, split_mul, split_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [TensorProduct.map_tmul]
  exact congrArg₂ (fun a b => a ⊗ₜ[k] b)
    (congrArg (fun t => ModuleCat.Hom.hom t x)
      ((B.right (.op (s.p i))).asHom.naturality f).symm)
    (congrArg (fun t => ModuleCat.Hom.hom t y) ((B.left (s.q i)).asHom.naturality g).symm)

theorem split_associativity (X Y Z : C) :
    B.split s (X ⊗ Y) Z ≫ B.split s X Y ▷ F.obj Z ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom =
      F.map (α_ X Y Z).hom ≫ B.split s X (Y ⊗ Z) ≫ F.obj X ◁ B.split s Y Z := by
  apply ModuleCat.hom_ext
  apply B.hom_ext
  intro v z
  obtain ⟨t,rfl⟩ := B.surjective X Y v
  induction t using TensorProduct.inductionOn with
  | add _ _ h h' =>
    simp only [fiberMul, map_add, TensorProduct.add_tmul] at h h' ⊢
    rw [h,h']
  | tmul x y =>
    let A := TensorProduct.assoc k (F.obj X) (F.obj Y) (F.obj Z)
    change A ((B.split s X Y).hom.rTensor (F.obj Z)
      ((B.split s (X ⊗ Y) Z).hom (fiberMul F (fiberMul F x y) z))) =
        (B.split s Y Z).hom.lTensor (F.obj X) ((B.split s X (Y ⊗ Z)).hom
          ((F.map (α_ X Y Z).hom).hom (fiberMul F (fiberMul F x y) z)))
    rw [mul_assoc, split_mul, split_mul]
    simp only [A, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, B.right_mul,
      B.left_mul, split_mul, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have e := congrArg (endEvaluation F Y y) (B.commute (s.q i) (s.p j)).eq
    exact congrArg (fun b => ((B.right (.op (s.p i))).asHom.app X).hom x ⊗ₜ[k]
      (b ⊗ₜ[k] ((B.left (s.q j)).asHom.app Z).hom z)) e

end BimoduleTensor
end CatLib
