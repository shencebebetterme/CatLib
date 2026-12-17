/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:31:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SourceMark
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Associativity, unit constraints and duality for marked lifts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory k D] [FusionCategory k E]
    {q : PivotalStructure D} {w : AbsoluteValue k ℝ≥0}

namespace SourceMark

variable {F : D ⥤ E} [F.Monoidal] {X Y Z W : E}
    (n : SourceNorm q w)

structure Coherent : Prop where
  assoc : ∀ X Y Z, n.r (α_ X Y Z).hom ≤ 1 ∧ n.r (α_ X Y Z).inv ≤ 1
  left : ∀ X, n.r (λ_ X).hom ≤ 1 ∧ n.r (λ_ X).inv ≤ 1
  right : ∀ X, n.r (ρ_ X).hom ≤ 1 ∧ n.r (ρ_ X).inv ≤ 1

variable {n}

theorem Good.left (x : SourceMark F X) {y : SourceMark F Y} {z : SourceMark F Z}
    {f : Y ⟶ Z} (h : Good n y z f) : Good n (x.tensor y) (x.tensor z) (X ◁ f) := by
  rw [← id_tensorHom]
  exact prod n (identity n x) h

theorem Good.right {x : SourceMark F X} {y : SourceMark F Y} {f : X ⟶ Y}
    (h : Good n x y f) (z : SourceMark F Z) : Good n (x.tensor z) (y.tensor z) (f ▷ Z) := by
  rw [← tensorHom_id]
  exact prod n h (identity n z)

omit [FusionCategory k E] [F.Monoidal] in
theorem Good.thenGood {x : SourceMark F X} {y : SourceMark F Y} {z : SourceMark F Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Good n x y f) (hg : Good n y z g) :
    Good n x z (f ≫ g) := comp n hf hg

namespace Coherent
variable (c : Coherent n) (x : SourceMark F X) (y : SourceMark F Y) (z : SourceMark F Z)
include c

theorem assoc_hom : Good n ((x.tensor y).tensor z) (x.tensor (y.tensor z)) (α_ X Y Z).hom := by
  refine ⟨(α_ x.src y.src z.src).hom,(c.assoc _ _ _).1,?_⟩
  simp only [tensor,Iso.trans_hom,Iso.symm_hom,μIso_inv,tensorIso_hom,map_associator,
    Category.assoc,μ_δ_assoc]
  rw [← whiskerLeft_comp_tensorHom,whiskerLeft_μ_δ_assoc,← MonoidalCategory.associator_naturality,
    ← whiskerRight_comp_tensorHom_assoc]

theorem assoc_inv : Good n (x.tensor (y.tensor z)) ((x.tensor y).tensor z) (α_ X Y Z).inv := by
  refine ⟨(α_ x.src y.src z.src).inv,(c.assoc _ _ _).2,?_⟩
  apply (cancel_epi (F.map (α_ x.src y.src z.src).hom)).mp
  rw [← Category.assoc,← F.map_comp,Iso.hom_inv_id,F.map_id,Category.id_comp]
  simp only [tensor,Iso.trans_hom,Iso.symm_hom,μIso_inv,tensorIso_hom,map_associator,
    Category.assoc,μ_δ_assoc]
  rw [← whiskerLeft_comp_tensorHom_assoc,whiskerLeft_μ_δ_assoc,← MonoidalCategory.associator_naturality_assoc,
    Iso.hom_inv_id,Category.comp_id,← whiskerRight_comp_tensorHom]

theorem left_hom : Good n ((one F).tensor x) x (λ_ X).hom := by
  refine ⟨(λ_ x.src).hom,(c.left _).1,?_⟩
  simp only [tensor,one,Iso.trans_hom,Iso.symm_hom,μIso_inv,εIso_inv,tensorIso_hom,
    map_leftUnitor,Category.assoc,tensorHom_def,leftUnitor_naturality]

theorem left_inv : Good n x ((one F).tensor x) (λ_ X).inv := by
  refine ⟨(λ_ x.src).inv,(c.left _).2,?_⟩
  simp only [tensor,one,Iso.trans_hom,Iso.symm_hom,μIso_inv,εIso_inv,tensorIso_hom,
    map_leftUnitor_inv,Category.assoc,μ_δ_assoc,tensorHom_def,whiskerRight_ε_η_assoc,
    leftUnitor_inv_naturality]

theorem right_hom : Good n (x.tensor (one F)) x (ρ_ X).hom := by
  refine ⟨(ρ_ x.src).hom,(c.right _).1,?_⟩
  simp only [tensor,one,Iso.trans_hom,Iso.symm_hom,μIso_inv,εIso_inv,tensorIso_hom,
    map_rightUnitor,Category.assoc,tensorHom_def',rightUnitor_naturality]

theorem right_inv : Good n x (x.tensor (one F)) (ρ_ X).inv := by
  refine ⟨(ρ_ x.src).inv,(c.right _).2,?_⟩
  simp only [tensor,one,Iso.trans_hom,Iso.symm_hom,μIso_inv,εIso_inv,tensorIso_hom,
    map_rightUnitor_inv,Category.assoc,μ_δ_assoc,tensorHom_def',whiskerLeft_ε_η_assoc,
    rightUnitor_inv_naturality]

end Coherent
end SourceMark
end CatLib.Frobenius
