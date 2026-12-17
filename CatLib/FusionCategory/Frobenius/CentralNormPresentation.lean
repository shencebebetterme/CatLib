/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:06:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralNormDual
public import CatLib.FusionCategory.Frobenius.MarkPresentation

/-! # A central functor gives integral lifts on presented words

The maps introduced by a change of presentation can be arbitrary.
We only bound the corresponding arrows between the source words.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralNorm
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open SourceMark
variable {k : Type} [Field k] {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory k D] [FusionCategory k E] {q : PivotalStructure D}
    {p : PivotalStructure E} {w : AbsoluteValue k ℝ≥0}
    {F : D ⥤ E} [F.Monoidal]

variable (F) in
/-- Use the specified dual of a source word as presentation of its image dual. -/
def dual : DualOver (k := k) F :=
  fun {_} x => ⟨x.srcᘁ, presentDual F x.iso⟩

/-- The only duality bounds required on the source. -/
structure DualBounds (n : SourceNorm q w) : Prop where
  cup (X : D) : n.r (η_ X (Xᘁ)) ≤ 1
  eval (X : D) : n.r (ε_ X (Xᘁ)) ≤ 1
  cap (X : D) : n.r (pivotalCap q X) ≤ 1

variable {n : SourceNorm q w}

theorem cups (h : DualBounds n) : Cups n (dual F) where
  cup {_} x := by
    refine ⟨η_ x.src (x.srcᘁ), h.cup _, ?_⟩
    apply (cancel_epi (ε F)).mp
    simp only [dual, SourceMark.tensor, SourceMark.one, Iso.trans_hom, Iso.symm_hom, μIso_inv, εIso_inv,
      tensorIso_hom, ε_η_assoc]
    simpa only [Category.assoc] using present_cup F x.iso
  eval {_} x := by
    refine ⟨ε_ x.src (x.srcᘁ), h.eval _, ?_⟩
    apply (cancel_epi (μ F (x.srcᘁ) x.src)).mp
    simp only [dual, SourceMark.tensor, SourceMark.one, Iso.trans_hom, Iso.symm_hom, μIso_inv, εIso_inv,
      tensorIso_hom, Category.assoc, μ_δ_assoc]
    exact (present_eval F x.iso).symm

theorem pivotal (h : DualBounds n) (hf : PreservesPivot F q p) :
    SourceMark.Pivotal n (dual F) p := by
  intro X x
  refine ⟨pivotalCap q x.src, h.cap _, ?_⟩
  apply (cancel_epi (μ F x.src (x.srcᘁ))).mp
  simp only [dual, SourceMark.tensor, SourceMark.one, Iso.trans_hom, Iso.symm_hom, μIso_inv, εIso_inv,
    tensorIso_hom, Category.assoc, μ_δ_assoc]
  exact (present_cap F hf x.iso).symm

variable [BraidedCategory D]

variable (F) in
/-- The half-braidings supplied by a central functor, restricted to its images. -/
structure CentralLift where
  half : ∀ A, HalfBraiding (F.obj A)
  braid (A B : D) :
    μ F A B ≫ F.map (β_ A B).hom = ((half A).β (F.obj B)).hom ≫ μ F B A

/-- Both crossings are integral in the source. -/
def Crossings (n : SourceNorm q w) : Prop :=
  ∀ A B : D, n.r (β_ A B).hom ≤ 1 ∧ n.r (β_ A B).inv ≤ 1

theorem central (c : CentralLift (k := k) F) (h : Crossings n) : SourceMark.Central n F := by
  intro X x
  let u := TensorIdentityAut.transportHalfBraiding (c.half x.src) x.iso
  refine ⟨u, ?_⟩
  intro Y y
  have e : F.map (β_ x.src y.src).hom ≫ (y.tensor x).iso.hom =
      (x.tensor y).iso.hom ≫ (u.β Y).hom := by
    apply (cancel_epi (μ F x.src y.src)).mp
    simp only [SourceMark.tensor, Iso.trans_hom, Iso.symm_hom, μIso_inv, tensorIso_hom,
      Category.assoc, μ_δ_assoc]
    rw [← Category.assoc, c.braid, Category.assoc, μ_δ_assoc]
    simp only [u, TensorIdentityAut.transportHalfBraiding, Iso.trans_hom,
      whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, MonoidalCategory.tensorHom_def,
      Category.assoc]
    rw [whisker_exchange_assoc x.iso.inv y.iso.hom, ← comp_whiskerRight_assoc,
      Iso.hom_inv_id, id_whiskerRight, Category.id_comp, (c.half x.src).naturality_assoc]
  refine ⟨⟨(β_ x.src y.src).hom, (h _ _).1, e⟩, (β_ x.src y.src).inv, (h _ _).2, ?_⟩
  apply (cancel_epi (F.map (β_ x.src y.src).hom)).mp
  rw [← Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.id_comp,
    ← Category.assoc, e, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CatLib.Frobenius.CentralNorm
