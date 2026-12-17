/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:14:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CrossAction
public import CatLib.FusionCategory.Frobenius.AssociateMotion

/-! # The rotation of four disk words by a block braid -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (addStrand addStrand_generator)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    {I : Type} [Fintype I] (F : I → C) {n m l : ℕ}

open BraidedCategory
variable {j : ℕ} (a : Fin n → I) (b : Fin m → I) (d : Fin l → I) (e : Fin j → I)

local notation "A" => word F a
local notation "B" => word F b
local notation "D" => word F d
local notation "E" => word F e

def turnHom : fourSource F a b d e ⟶ fourSource F e a b d :=
  (β_ ((A ⊗ B) ⊗ D) E).hom ≫ (α_ E (A ⊗ B) D).inv ≫ (α_ E A B).inv ▷ D

abbrev turning (n m l j : ℕ) : Family := fun N => cross (strand N) 0 (n+m+l) j

theorem turn_action :
    ∃ f, Motion F (joined a b d e) (joined e a b d) (turning n m l j) f ∧
      (fourIso a b d e F).hom ≫ f = turnHom F a b d e ≫ (fourIso e a b d F).hom := by
  obtain ⟨f,hf,eq⟩ := cross_action F (concat (concat a b) d) e
  obtain ⟨g,hg,eg⟩ := associate_action F e (concat a b) d
  obtain ⟨k,hk,ek⟩ := associate_action F e a b
  obtain ⟨v,hv,ev⟩ := hk.extend F d
  refine ⟨_,hf.comp (hg.comp hv (fun _ => 1) (one_mul _).symm)
    (turning n m l j) (one_mul _).symm,?_⟩
  simp only [fourIso,Iso.trans_hom,whiskerRightIso_hom,turnHom,Category.assoc]
  rw [← Category.assoc (concatIso F _ _).hom f,eq,Category.assoc,
    braiding_naturality_left_assoc,whiskerLeft_comp,Category.assoc,
    ← Category.assoc (concatIso F _ _).hom g,← Category.assoc (E ◁ (concatIso F (concat a b) d).hom),eg]
  simp only [Category.assoc]
  rw [associator_inv_naturality_middle_assoc,ev,← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc,Category.assoc (E ◁ _),ek]
  simp only [comp_whiskerRight,Category.assoc]

end CatLib.Frobenius.Disk
