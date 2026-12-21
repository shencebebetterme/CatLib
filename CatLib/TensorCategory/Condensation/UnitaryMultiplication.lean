/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:32:24 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.QSystem
public import CatLib.TensorCategory.Unitary.CoisometricTensorator

/-! # Detecting the Frobenius law by unitary left multiplications -/
@[expose] public section
noncomputable section
namespace CatLib.UnitaryMultiplication
open CategoryTheory MonoidalCategory MonObj UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [UnitaryMonoidalCategory C] {A : C} [MonObj A] {X : C}

omit [DaggerCategory C] [UnitaryMonoidalCategory C] in
def left (u : X ⟶ A) := u ▷ A ≫ μ[A]

omit [DaggerCategory C] [UnitaryMonoidalCategory C] in
theorem intertwine (u : X ⟶ A) :
    left u ▷ A ≫ μ[A] = (α_ X A A).hom ≫ X ◁ μ[A] ≫ left u := by
  rw [left,comp_whiskerRight,Category.assoc,MonObj.mul_assoc,associator_naturality_left_assoc,
    whisker_exchange_assoc]

theorem test (u : X ⟶ A) (r : IsCoisometry (left u))
    (l : left u ≫ dagger (left u) = 𝟙 _) :
    u ▷ A ≫ μ[A] ≫ dagger μ[A] =
      u ▷ A ≫ A ◁ dagger μ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
  have t := congrArg dagger (intertwine u)
  simp only [DaggerCategory.dagger_comp,dagger_whiskerRight,dagger_whiskerLeft,
    show dagger (α_ X A A).hom = _ from associator_unitary X A A,Category.assoc] at t
  have e := congrArg (fun z => left u ≫ z ≫ left u ▷ A) t
  rw [Category.assoc _ (dagger (left u) ▷ A),← comp_whiskerRight,r,id_whiskerRight,
    Category.comp_id,Category.assoc (dagger (left u)),← Category.assoc (left u),l,Category.id_comp,
    Category.assoc] at e
  rw [← whisker_exchange_assoc,associator_inv_naturality_left_assoc,
    ← comp_whiskerRight,← Category.assoc]
  exact e

theorem both (h : μ[A] ≫ dagger μ[A] = A ◁ dagger μ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A) :
    IsBimoduleComultiplication (dagger μ[A]) := by
  refine ⟨h,?_⟩
  simpa only [DaggerCategory.dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,
    DaggerCategory.dagger_dagger,Category.assoc,show dagger (α_ A A A).inv = (α_ A A A).hom from
      (associator_unitary A A A).symm] using congrArg dagger h

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {Y : C}

/-- A two-term Parseval identity with weight two and unitary translations
implies both normalized specialness and the two Frobenius equations. -/
theorem normalized (u : X ⟶ A) (v : Y ⟶ A)
    (total : dagger u ≫ u + dagger v ≫ v = (2 : ℂ) • 𝟙 A)
    (r : IsCoisometry (left u)) (s : IsCoisometry (left v))
    (l : left u ≫ dagger (left u) = 𝟙 _) (m : left v ≫ dagger (left v) = 𝟙 _) :
    IsNormalizedQSystem A := by
  have h := congrArg (fun z => z ▷ A) total
  simp only [MonoidalPreadditive.add_whiskerRight,comp_whiskerRight,
    MonoidalLinear.smul_whiskerRight,id_whiskerRight] at h
  constructor
  · apply both
    apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
    dsimp only
    have e (z : A ⊗ A ⟶ A ⊗ A) : (2 : ℂ) • z = ((2 : ℂ) • 𝟙 (A ⊗ A)) ≫ z := by simp
    rw [e,e (A ◁ _ ≫ _),← h,Preadditive.add_comp,Preadditive.add_comp]
    simp only [Category.assoc,test u r l,test v s m]
  · apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
    dsimp only
    have e := congrArg (fun z => dagger μ[A] ≫ z ≫ μ[A]) h
    simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc,Linear.smul_comp,
      Linear.comp_smul,Category.id_comp] at e
    unfold IsCoisometry left at r s
    rw [DaggerCategory.dagger_comp,dagger_whiskerRight,Category.assoc] at r s
    rw [← e,r,s,two_smul]

end CatLib.UnitaryMultiplication
