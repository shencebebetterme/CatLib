/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:24:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MiddleCycles
public import CatLib.FusionCategory.Frobenius.ComparisonProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The balancing relation on degree-zero homology

The first differential imposes balancing over the selected slots.
Consequently the two outside actions of every selected invariant
on the quotient agree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [Abelian C] [MonoidalPreadditive C] [PreservesFiniteColimits (tensorLeft B)]
    [PreservesFiniteColimits (tensorRight B)]
    (q : B ⟶ B) (hq : q ≫ q = q)
    (hc : (q ⊗ₘ q) ≫ μ[B] ≫ q = (q ⊗ₘ q) ≫ μ[B])
attribute [local instance] bimodAbelian
local notation "P" => Bimod.regular (Mon.mk B)
local notation "T" => step B (Bimod.regular (Mon.mk B))
local notation "G" => middleBar B q hq hc
local notation "j" => middleInclusion B q hq hc
local notation "r" => retractMiddle B q hq hc
local notation "U" => cokernel (HomologicalComplex.d G 1 0)

def project : T ⟶ U := r 0 ≫ cokernel.π _
local notation "π" => project B q hq hc

theorem project_epi : Epi π := by
  let : Epi (r 0) := epi_of_epi_fac (show (j).f 0 ≫ r 0 = 𝟙 _ from
    Bimod.hom_ext _ _ (middle_comp_retract B q hq hc 0))
  unfold project
  infer_instance

theorem project_mul :
    π ≫ productMap B G j = last B P := by
  rw [project, Category.assoc, ← productMap_π, ← Category.assoc]
  have e : r 0 ≫ (j).f 0 = 𝟙 _ := by
    apply Bimod.hom_ext
    change (r 0).hom ≫ ((j).f 0).hom = _
    rw [retractMiddle_comp]
    exact id_whiskerRight B B
  erw [e, Category.id_comp, d_zero]

theorem project_relation :
    (B ◁ q) ▷ B ≫ μ[B] ▷ B ≫ (π).hom =
      (B ◁ q) ▷ B ≫ right B B ≫ (π).hom := by
  have z : middleProjector B P q 1 ≫ d B P 1 ≫ π = 0 := by
    have he : r 1 ≫ (j).f 1 = middleProjector B P q 1 :=
      Bimod.hom_ext _ _ (retractMiddle_comp B q hq hc 1)
    have comm : (j).f 1 ≫ d B P 1 = (G).d 1 0 ≫ (j).f 0 :=
      Bimod.hom_ext _ _ (middle_comm B q hq hc 0).symm
    rw [← he, Category.assoc, ← Category.assoc ((j).f 1), comm, project,
      Category.assoc, ← Category.assoc ((j).f 0),
      show (j).f 0 ≫ r 0 = 𝟙 _ from Bimod.hom_ext _ _ (middle_comp_retract B q hq hc 0),
      Category.id_comp, cokernel.condition, comp_zero]
  rw [d_succ B P 0] at z
  rw [d_zero, pow_one, neg_one_smul, ← sub_eq_add_neg, Preadditive.sub_comp,
    Preadditive.comp_sub, sub_eq_zero] at z
  have t := congrArg Bimod.Hom.hom z
  change (𝟙 B ⊗ₘ q) ▷ B ≫ μ[B] ▷ B ≫ (π).hom =
    (𝟙 B ⊗ₘ q) ▷ B ≫ right B B ≫ (π).hom at t
  rwa [id_tensorHom] at t

omit [Abelian C] [MonoidalPreadditive C] [PreservesFiniteColimits (tensorLeft B)]
    [PreservesFiniteColimits (tensorRight B)] in
theorem right_step (a : 𝟙_ C ⟶ B) :
    Invariant.right B T a = B ◁ Invariant.right B P a := by
  change (ρ_ (B ⊗ B)).inv ≫ _ ◁ a ≫ right B B =
    B ◁ ((ρ_ B).inv ≫ B ◁ a ≫ μ[B])
  unfold right
  monoidal

variable [BraidedCategory C] [IsCommMonObj B]

theorem project_balance (a : 𝟙_ C ⟶ B) (ha : a ≫ q = a) :
    Invariant.left B U a = Invariant.right B U a := by
  let := project_epi B q hq hc
  suffices he : Invariant.left B T a ≫ (π).hom = Invariant.right B T a ≫ (π).hom by
    have t : Invariant.leftEnd B T a ≫ π = Invariant.rightEnd B T a ≫ π :=
      Bimod.hom_ext _ _ he
    rw [Invariant.leftEnd_natural, Invariant.rightEnd_natural, cancel_epi] at t
    exact congrArg Bimod.Hom.hom t
  let i := (ρ_ B).inv ≫ B ◁ a
  have hi : i ≫ B ◁ q = i := by rw [show i = (ρ_ B).inv ≫ B ◁ a from rfl,
    Category.assoc, ← whiskerLeft_comp, ha]
  have t := congrArg (fun f => i ▷ B ≫ f) (project_relation B q hq hc)
  have hi' : i ▷ B ≫ (B ◁ q) ▷ B = i ▷ B := by rw [← comp_whiskerRight, hi]
  simp only [← Category.assoc, hi'] at t
  have hs : i ▷ B ≫ right B B = B ◁ Invariant.left B P a := by
    change ((ρ_ B).inv ≫ B ◁ a) ▷ B ≫ right B B = B ◁ ((λ_ B).inv ≫ a ▷ B ≫ μ[B])
    unfold right
    monoidal
  rw [hs, ← comp_whiskerRight, show i ≫ μ[B] = Invariant.right B P a from Category.assoc _ _ _] at t
  rw [left_step, right_step, Invariant.regular B a]
  rw [Invariant.regular B a] at t
  exact t

end CatLib.Frobenius.Hochschild.Bar
