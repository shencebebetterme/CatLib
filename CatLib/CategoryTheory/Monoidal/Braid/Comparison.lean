/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:59:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Interpretation

/-! # A braided functor on coloured braids is determined by its generators -/

@[expose] public section
noncomputable section
namespace CatLib.FreeBraided
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.Monoidal
  StringDiagram Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I : Type*} {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (F : FreeBraided I ⥤ C) [F.Braided] {a b : Boundary I}

/-- The components obtained by iterating the monoidal constraints. -/
def compareWord : (a : Boundary I) → a.obj (F.obj ∘ generator) ≅ F.obj ⟨a⟩
  | .empty => εIso F
  | .wire _ => Iso.refl _
  | .pair a b => (compareWord a ⊗ᵢ compareWord b) ≪≫ μIso F _ _

theorem compare_natural (p : StructuralPath I a b) :
    (compareWord F a).hom ≫ F.map (ofPath p) =
      (p.iso (F.obj ∘ generator)).hom ≫ (compareWord F b).hom := by
  induction p with
  | refl a =>
    rw [show ofPath (.refl a) = 𝟙 _ from rfl, F.map_id, Category.comp_id,
      StructuralPath.iso, Iso.refl_hom, Category.id_comp]
  | symm p h =>
    rw [StructuralPath.iso, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← h,
      Category.assoc, ← F.map_comp,
      show ofPath p ≫ ofPath p.symm = 𝟙 _ from Subtype.ext (p.iso _).hom_inv_id,
      F.map_id, Category.comp_id]
  | trans p q h k =>
    rw [show ofPath (p.trans q) = ofPath p ≫ ofPath q from rfl, F.map_comp,
      ← Category.assoc, h, Category.assoc, k, StructuralPath.iso, Iso.trans_hom, Category.assoc]
  | pair p q h k =>
    rw [show ofPath (p.pair q) = ofPath p ⊗ₘ ofPath q from rfl]
    simp only [StructuralPath.iso, tensorIso_hom, compareWord, Iso.trans_hom, μIso_hom,
      Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, h, k]
  | assoc x y z =>
    rw [show ofPath (.assoc x y z) = (α_ (⟨x⟩ : FreeBraided I) ⟨y⟩ ⟨z⟩).hom from rfl]
    simp only [StructuralPath.iso, compareWord, Iso.trans_hom, μIso_hom, tensorIso_hom, obj,
      Category.assoc, ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc]
    erw [associativity, associator_naturality_assoc]
    rfl
  | left x =>
    rw [show ofPath (.left x) = (λ_ (⟨x⟩ : FreeBraided I)).hom from rfl]
    simp only [StructuralPath.iso, compareWord, Iso.trans_hom, εIso_hom, μIso_hom, tensorIso_hom,
      obj, tensorHom_def', Category.assoc]
    erw [← left_unitality F, leftUnitor_naturality]
  | swap x y =>
    rw [show ofPath (.swap x y) = (β_ (⟨x⟩ : FreeBraided I) ⟨y⟩).hom from rfl]
    simp only [StructuralPath.iso, compareWord, Iso.trans_hom, μIso_hom, tensorIso_hom, obj,
      Category.assoc, Functor.LaxBraided.braided, braiding_naturality_assoc]

/-- Interpret the colours by the values of the functor on single wires. -/
def comparison : interpret (F.obj ∘ generator) ≅ F :=
  NatIso.ofComponents (fun X => compareWord F X.word) (by
    intro A B f
    obtain ⟨p, rfl⟩ := generated f
    rw [interpret_path]
    exact (compare_natural F p).symm)

instance comparisonMonoidal : NatTrans.IsMonoidal (comparison F).hom where
  unit := Category.id_comp _
  tensor _ _ := Category.id_comp _

end CatLib.FreeBraided
