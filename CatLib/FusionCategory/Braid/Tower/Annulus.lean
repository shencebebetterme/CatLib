/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:28:14 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Corners
public import CatLib.CategoryTheory.Monoidal.ArtinBraid
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # A spectral test for mixing paths under a braid crossing -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open ArtinBraid MonoidalPreadditive MonoidalLinear BraidedCategory
variable {i j k z x : SimpleClass C} {r : RibbonStructure C}
local notation "t" => twistScalar ℂ r
local notation "B" => Iso.hom (lastCrossing x.rep z.rep)
local notation "A" => r.θ.hom.app (z.rep ⊗ x.rep) ▷ x.rep
local notation "W" => (z.rep ⊗ x.rep) ⊗ x.rep

theorem eigen_out (r : RibbonStructure C) {i : L} (f : X ⟶ i.rep) :
    r.θ.hom.app X ≫ f = twistScalar ℂ r i • f := by
  rw [← show f ≫ r.θ.hom.app i.rep = r.θ.hom.app X ≫ f from r.θ.hom.naturality f,
    ← twistScalar_smul_id ℂ r i,Linear.comp_smul,comp_id]

theorem annulus (r : RibbonStructure C) (z x : L) :
    (lastCrossing x.rep z.rep).hom ≫ r.θ.hom.app (z.rep ⊗ x.rep) ▷ x.rep ≫
    (lastCrossing x.rep z.rep).hom ≫ r.θ.hom.app (z.rep ⊗ x.rep) ▷ x.rep =
      twistScalar ℂ r z • r.θ.hom.app ((z.rep ⊗ x.rep) ⊗ x.rep) := by
  have mono :
      (doubleBraiding (z.rep ⊗ x.rep) x.rep).hom =
      (lastCrossing x.rep z.rep).hom ≫ (doubleBraiding z.rep x.rep).hom ▷ x.rep ≫
        (lastCrossing x.rep z.rep).hom := by
    simp only [doubleBraiding, Iso.trans_hom, lastCrossing, Iso.symm_hom,
      whiskerLeftIso_hom, braiding_tensor_left_hom, braiding_tensor_right_hom, comp_whiskerRight]
    monoidal
  rw [r.tensor,← twistScalar_smul_id ℂ r z,← twistScalar_smul_id ℂ r x]
  rw [r.tensor,mono,r.tensor,← twistScalar_smul_id ℂ r z,← twistScalar_smul_id ℂ r x]
  simp only [MonoidalCategory.tensorHom_def,smul_whiskerRight,whiskerLeft_smul,
    Linear.comp_smul,Linear.smul_comp,id_whiskerRight,whiskerLeft_id,comp_id,smul_smul]
  simp only [assoc]
  module

theorem square (r : RibbonStructure C) (z x : L) :
    (twistScalar ℂ r x)^2 • ((lastCrossing x.rep z.rep).hom ≫
      (lastCrossing x.rep z.rep).hom) =
    (α_ z.rep x.rep x.rep).hom ≫ z.rep ◁ r.θ.hom.app (x.rep ⊗ x.rep) ≫
      (α_ z.rep x.rep x.rep).inv := by
  rw [r.tensor,← twistScalar_smul_id ℂ r x]
  simp only [lastCrossing, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    doubleBraiding, MonoidalCategory.tensorHom_def,smul_whiskerRight,whiskerLeft_smul,
    Linear.comp_smul,Linear.smul_comp,id_whiskerRight,whiskerLeft_id,comp_id,smul_smul,
    whiskerLeft_comp,assoc,Iso.inv_hom_id_assoc,pow_two]

/-- A path through j cannot be invariant when its predicted square eigenvalue
is absent from the tensor square of the generator. -/
def Excluded (r : RibbonStructure C) (x z i j : SimpleClass C) : Prop :=
  ∀ l, Occurs (x.rep ⊗ x.rep) l → Edge l.rep z i →
    twistScalar ℂ r z * twistScalar ℂ r i * twistScalar ℂ r x ^ 2 ≠
      twistScalar ℂ r j ^ 2 * twistScalar ℂ r l

theorem Excluded.input (h : Excluded r x z i j) {f : i.rep ⟶ W}
    (a : f ≫ A = t j • f) (b : (f ≫ B) ≫ A = t j • (f ≫ B)) : f = 0 := by
  have inv : A ≫ B ≫ A ≫ B = t z • r.θ.hom.app W := by
    rw [← cancel_epi B,reassoc_of% (annulus r z x),
      Linear.smul_comp,Linear.comp_smul]
    exact congrArg (fun v => t z • v) (r.θ.hom.naturality B).symm
  have c := congrArg (fun v => f ≫ v) inv
  rw [Linear.comp_smul,eigen,smul_smul,← assoc,a,Linear.smul_comp,← assoc,← assoc,b,
    Linear.smul_comp,smul_smul,assoc,← pow_two] at c
  have d := congrArg (fun v => t j ^ 2 • (f ≫ v)) (square r z x)
  rw [Linear.comp_smul,smul_comm,c,smul_smul,mul_comm] at d
  obtain ⟨V⟩ := Semisimple.AlgebraicFrame.nonempty (k:=ℂ)
    (IsMultifusionCategory.semisimple (k:=ℂ) (x.rep ⊗ x.rep))
  let α := α_ z.rep x.rep x.rep
  suffices f ≫ α.hom = 0 from (cancel_mono α.hom).mp (by rw [this,zero_comp])
  rw [← comp_id (f ≫ α.hom),← whiskerLeft_id,← V.total,whiskerLeft_sum,Preadditive.comp_sum]
  apply Finset.sum_eq_zero
  intro l _
  rw [whiskerLeft_comp,← assoc]
  by_cases n : V.π l = 0
  · simp [n]
  have u := congrArg (fun v => v ≫ α.hom ≫ z.rep ◁ V.π l) d
  dsimp only [α] at u
  simp only [Linear.smul_comp,assoc,Iso.inv_hom_id_assoc,← whiskerLeft_comp,eigen_out,
    whiskerLeft_smul,Linear.comp_smul,smul_smul] at u
  by_contra nz
  have non : f ≫ α.hom ≫ z.rep ◁ V.π l ≠ 0 := fun g => nz (by rw [assoc f,g,zero_comp])
  exact h _ (occurs_of_out n) (occurs_of_in non) (smul_left_injective ℂ non u)

theorem Excluded.output (h : Excluded r x z i j) {f : W ⟶ i.rep}
    (a : A ≫ f = t j • f) (b : A ≫ B ≫ f = t j • (B ≫ f)) : f = 0 := by
  have c := congrArg (fun v => v ≫ f) (annulus r z x)
  simp only [assoc,Linear.smul_comp,eigen_out,a,Linear.comp_smul,b,smul_smul,← pow_two] at c
  have d := congrArg (fun v => t j ^ 2 • (v ≫ f)) (square r z x)
  simp only [Linear.smul_comp,assoc] at d
  rw [smul_comm,c,smul_smul,mul_comm] at d
  obtain ⟨V⟩ := Semisimple.AlgebraicFrame.nonempty (k:=ℂ)
    (IsMultifusionCategory.semisimple (k:=ℂ) (x.rep ⊗ x.rep))
  let α := α_ z.rep x.rep x.rep
  suffices α.inv ≫ f = 0 from (cancel_epi α.inv).mp (by rw [this,comp_zero])
  rw [← id_comp (α.inv ≫ f),← whiskerLeft_id,← V.total,whiskerLeft_sum,Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro l _
  rw [whiskerLeft_comp,assoc]
  by_cases n : V.ι l = 0
  · simp [n]
  have u := congrArg (fun v => (z.rep ◁ V.ι l ≫ α.inv) ≫ v) d
  dsimp only [α] at u
  simp only [Linear.comp_smul,assoc,Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc,eigen,
    whiskerLeft_smul,Linear.smul_comp,smul_smul] at u
  by_contra nz
  have non : z.rep ◁ V.ι l ≫ α.inv ≫ f ≠ 0 := fun g => nz (by rw [g,comp_zero])
  exact h _ (occurs_of_in n) (occurs_of_out non) (smul_left_injective ℂ non u)

end CatLib.BraidTower
