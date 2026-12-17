/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:28:00 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.BalancedTrace
public import CatLib.TensorCategory.Sphericalization.SphericalCover
public import CatLib.TensorCategory.Sphericalization.SphericalChannels
public import CatLib.TensorCategory.Sphericalization.SphericalDescent

/-! # Monoidality of a fourth-dual comparison

Naturality extends the tensor identity on pairs of simples to arbitrary objects.
For the square of a double-dual comparison, balance of its simple components
provides the identity by comparing the two traces on their tensor product.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace CatLib

open FusionCenter

set_option backward.isDefEq.respectTransparency false

section Naturality

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Naturality of the composite tensor comparison for the fourth dual. -/
private theorem fourth_tensor_natural {A A' B B' : C} (a : A ⟶ A') (b : B ⟶ B') :
    let F := doubleDual C
    (F.map (F.map a) ⊗ₘ F.map (F.map b)) ≫
      (doubleDualTensor (F.obj A') (F.obj B')).hom ≫ F.map (doubleDualTensor A' B').hom =
      (doubleDualTensor (F.obj A) (F.obj B)).hom ≫ F.map (doubleDualTensor A B).hom ≫
        F.map (F.map (a ⊗ₘ b)) := by
  intro F
  have h := congrArg F.map (doubleDualTensor_natural a b)
  rw [F.map_comp, F.map_comp] at h
  rw [← Category.assoc, doubleDualTensor_natural (F.map a) (F.map b), Category.assoc, h]

end Naturality

section Multifusion

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsMultifusionCategory k C]

include k in
/-- A natural fourth duality preserves tensor products whenever it does so on
pairs of simple representatives. -/
theorem fourthDualTensorCompatible_of_simples (δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C)
    (hd : ∀ i j : SimpleClass C, δ.hom.app (i.rep ⊗ j.rep) = (δ.hom.app i.rep ⊗ₘ δ.hom.app j.rep) ≫
      (doubleDualTensor ((doubleDual C).obj i.rep) ((doubleDual C).obj j.rep)).hom ≫
        (doubleDual C).map (doubleDualTensor i.rep j.rep).hom) : FourthDualTensorCompatible δ := by
  intro X Y
  apply hom_ext_from_tensor_simples k
  intro i j a b
  let F := doubleDual C
  have ha : a ≫ δ.hom.app X = δ.hom.app i.rep ≫ F.map (F.map a) := δ.hom.naturality a
  have hb : b ≫ δ.hom.app Y = δ.hom.app j.rep ≫ F.map (F.map b) := δ.hom.naturality b
  calc
    _ = δ.hom.app (i.rep ⊗ j.rep) ≫ F.map (F.map (a ⊗ₘ b)) := δ.hom.naturality _
    _ = (δ.hom.app i.rep ⊗ₘ δ.hom.app j.rep) ≫
        (F.map (F.map a) ⊗ₘ F.map (F.map b)) ≫
          (doubleDualTensor (F.obj X) (F.obj Y)).hom ≫ F.map (doubleDualTensor X Y).hom := by
      rw [hd, Category.assoc, Category.assoc, fourth_tensor_natural]
    _ = _ := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, ← ha, ← hb,
        ← tensorHom_comp_tensorHom, Category.assoc]

end Multifusion

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

include k in
/-- Suppose a natural double-dual comparison `p` balances the traces on simple
objects and their pairwise tensor products. Squaring it gives a monoidal
fourth-dual comparison. -/
theorem fourthSquare_tensorCompatible_of_balanced_tensor (p : 𝟭 C ≅ doubleDual C)
    (balanced : ∀ i : SimpleClass C, leftQuantumTrace (p.app i.rep).hom =
      leftQuantumTrace (rightAdjointMate (p.app i.rep).inv))
    (ht : ∀ i j : SimpleClass C,
      let t := ((p.app i.rep) ⊗ᵢ (p.app j.rep)) ≪≫ doubleDualTensor i.rep j.rep
      ∀ f : i.rep ⊗ j.rep ⟶ i.rep ⊗ j.rep,
        leftQuantumTrace (f ≫ t.hom) = leftQuantumTrace (rightAdjointMate f ≫ rightAdjointMate t.inv)) :
    FourthDualTensorCompatible (SphericalCover.fourthSquare p) := by
  let F := doubleDual C
  have hp (i : SimpleClass C) : quantumDimension k (p.app i.rep).hom =
      quantumDimension k (X := (i.repᘁ : C)) (rightAdjointMate (p.app i.rep).inv) :=
    congrArg (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (balanced i)
  apply fourthDualTensorCompatible_of_simples k
  intro i j
  let X := i.rep
  let Y := j.rep
  let t := ((p.app X) ⊗ᵢ (p.app Y)) ≪≫ doubleDualTensor X Y
  have eq : t.hom ≫ F.map t.hom = (p.app (X ⊗ Y)).hom ≫ F.map (p.app (X ⊗ Y)).hom :=
    balanced_lift_square k p hp t (ht i j)
  rw [SphericalCover.fourthSquare_hom, SphericalCover.fourthSquare_hom,
    SphericalCover.fourthSquare_hom]
  change (p.app (X ⊗ Y)).hom ≫ F.map (p.app (X ⊗ Y)).hom =
    (((p.app X).hom ≫ F.map (p.app X).hom) ⊗ₘ ((p.app Y).hom ≫ F.map (p.app Y).hom)) ≫ _
  rw [← eq]
  change (((p.app X).hom ⊗ₘ (p.app Y).hom) ≫ (doubleDualTensor X Y).hom) ≫
    F.map (((p.app X).hom ⊗ₘ (p.app Y).hom) ≫ (doubleDualTensor X Y).hom) = _
  rw [F.map_comp, Category.assoc, ← Category.assoc (doubleDualTensor X Y).hom,
    ← doubleDualTensor_natural, Category.assoc, ← Category.assoc ((p.app X).hom ⊗ₘ (p.app Y).hom),
    tensorHom_comp_tensorHom]

include k in
/-- A natural double-dual comparison `p` with equal left and right traces on
each simple representative has monoidal square. -/
theorem fourthSquare_tensorCompatible_of_balanced_simples (p : 𝟭 C ≅ doubleDual C)
    (balanced : ∀ i : SimpleClass C, leftQuantumTrace (p.app i.rep).hom =
      leftQuantumTrace (rightAdjointMate (p.app i.rep).inv)) :
    FourthDualTensorCompatible (SphericalCover.fourthSquare p) :=
  fourthSquare_tensorCompatible_of_balanced_tensor k p balanced fun i j =>
    FusionCenter.tensorLift_trace_balanced (X := i.rep) (Y := j.rep) k
      (p.app i.rep) (p.app j.rep) (balanced i) (balanced j)

end CatLib
