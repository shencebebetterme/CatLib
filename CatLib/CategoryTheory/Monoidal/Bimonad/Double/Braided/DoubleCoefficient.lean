/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:49:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Reduction
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Inclusions
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.BothSides

/-! # The R-matrix of the braided Hopf algebra double on the ordinary coend -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Braided.Double
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
open Bimonad
variable [BraidedCategory C] [RigidCategory C] (p : Universal (𝟭 C) (𝟭 C)) (A : C) [HopfObj A]
open scoped Centralizer MonObj ComonObj HopfObj
local notation "R" => RightAlgebra.action A
local notation "U" => tensorCoend p A
local notation "H" => Universal.obj p
local notation "K" => Aᘁ ⊗ H
local notation "D" => carrier p A

def create : H ⟶ A ⊗ (K) :=
  (λ_ H).inv ≫ η_ A (Aᘁ) ▷ H ≫ (α_ _ _ _).hom

def coefficient : H ⊗ H ⟶ (D) ⊗ (D) :=
  Coefficient.counit p ▷ H ≫ (λ_ H).hom ≫ create p A ≫
    (Insert.first A (U) ⊗ₘ Insert.second A (U))

variable [IsIso 𝒮[A]]
local instance : RigidCategory (R).T.Algebra := rigidity A

theorem coefficient_app (X Y : C) :
    Coefficient.decode p (coefficient p A) X Y = (matrix p A).R.app X Y := by
  rw [coefficient,Coefficient.reduce]
  have e := Insert.matrix A (U) X Y
  refine Eq.trans ?_ e.symm
  erw [tensor_coaction]
  rfl

omit [RigidCategory C] [IsIso 𝒮[A]] in
theorem transfer_heq {V W : Augmented C} (h : V = W) (q : Presentation A V) (X Y : C) :
    HEq (q.matrix.R.app X Y) ((h ▸ q : Presentation A W).matrix.R.app X Y) := by
  cases h
  rfl

theorem encoded :
    letI := algebra p A
    Coefficient.matrix p (presentation p A).matrix = coefficient p A := by
  let := algebra p A
  symm
  apply Coefficient.unique
  intro X Y
  refine (coefficient_app p A X Y).trans ?_
  exact eq_of_heq (transfer_heq A (modules_eq p A)
    ⟨iso p A,matrix p A,braided p A,over p A⟩ X Y)

end CatLib.HopfDouble.Braided.Double
