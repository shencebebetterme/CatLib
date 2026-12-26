/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Infinity.InvertibleEdge
public import CatLib.HigherCategory.Infinity.LocalObjects.OpHomotopyLifting
public import CatLib.HigherCategory.Infinity.NerveLeftFibration
public import CatLib.HigherCategory.SimplicialSet.NerveOppositeCategory
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Join.Basic
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
/-! # A sifted category whose nerve is not sifted -/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace CatLib.HigherCategory.SiftedCategory

open InfinityCat

section

variable {C D : Type u} [Category.{v} C] [Category.{v} D] (P : C ⥤ D)

/-- The nerve of a functor fibred in groupoids is a right fibration. -/
theorem isRightFibration_nerveMap_of_existsUnique
    (hlift : ∀ (a : C) {S : D} (f : S ⟶ P.obj a), ∃ (b : C) (φ : b ⟶ a), P.IsHomLift f φ)
    (hfac : ∀ {a b : C} (φ : b ⟶ a) ⦃c : C⦄ (g : c ⟶ a) (w : P.obj c ⟶ P.obj b),
      w ≫ P.map φ = P.map g → ∃! χ : c ⟶ b, P.map χ = w ∧ χ ≫ φ = g) :
    IsRightFibration (nerveMap P) := by
  have hl : SSet.leftFibrations (nerveMap P.op) := by
    refine leftFibrations_nerveMap_of_existsUnique P.op (fun a {S} f ↦ ?_)
      fun {a b} φ {c} g w hw ↦ ?_
    · obtain ⟨b, φ, hφ⟩ := hlift a.unop f.unop
      refine ⟨op b, φ.op, ?_⟩
      refine IsHomLift.of_fac P.op f φ.op rfl
        (congrArg op (IsHomLift.domain_eq P f.unop φ)) ?_
      apply Quiver.Hom.unop_inj
      simpa using IsHomLift.fac P f.unop φ
    · obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := hfac φ.unop g.unop w.unop (congrArg Quiver.Hom.unop hw)
      refine ⟨χ.op, ⟨congrArg Quiver.Hom.op h₁, congrArg Quiver.Hom.op h₂⟩, fun χ' h' ↦ ?_⟩
      exact Quiver.Hom.unop_inj (hu χ'.unop
        ⟨congrArg Quiver.Hom.unop h'.1, congrArg Quiver.Hom.unop h'.2⟩)
  let rev : ∀ (A : Type u) [Category.{v} A], nerve A ≅ (nerve Aᵒᵖ).op := fun A _ ↦
    { hom := nerveMap (opOp A)
      inv := nerveMap (unopUnop A) : nerve A ≅ nerve Aᵒᵖᵒᵖ } ≪≫ SSet.nerveOppositeIso Aᵒᵖ
  have hrev : nerveMap P ≫ (rev D).hom = (rev C).hom ≫ opFunctor.map (nerveMap P.op) := rfl
  intro n i hi σ₀ τ h
  obtain ⟨σ, h₁, h₂⟩ := isRightFibration_op hl n i hi (σ₀ ≫ (rev C).hom) (τ ≫ (rev D).hom)
    (by rw [Category.assoc, ← hrev, reassoc_of% h])
  refine ⟨σ ≫ (rev C).inv, by rw [← Category.assoc, h₁, Category.assoc, Iso.hom_inv_id,
    Category.comp_id], (cancel_mono (rev D).hom).1 ?_⟩
  rw [Category.assoc, Category.assoc, hrev, Iso.inv_hom_id_assoc, h₂]

end

end CatLib.HigherCategory.SiftedCategory
