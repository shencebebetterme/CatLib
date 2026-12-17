/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:10:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Monoidal endomorphisms on rigid sources

An endomorphism preserving both parts of an exact pairing is invertible:
its inverse is the mate of the endomorphism on the dual object.
This works for a strong monoidal functor into any monoidal target.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- The mate of `b` inverts `a` when `(a,b)` preserves the cup and cap. -/
theorem isIso_of_preserves_pairing {X Y : D} [ExactPairing X Y] (a : X ⟶ X) (b : Y ⟶ Y)
    (cap : (b ⊗ₘ a) ≫ ε_ X Y = ε_ X Y)
    (cup : η_ X Y ≫ (a ⊗ₘ b) = η_ X Y) : IsIso a := by
  let : HasLeftDual Y := ⟨X⟩
  refine ⟨ᘁb, ?_, ?_⟩
  · have eq : Y ◁ (a ≫ ᘁb) ≫ ε_ (ᘁY : D) Y = Y ◁ 𝟙 (ᘁY : D) ≫ ε_ (ᘁY : D) Y := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, leftAdjointMate_comp_evaluation,
        whiskerLeft_id, Category.id_comp]
      simpa only [tensorHom_def', Category.assoc] using! cap
    apply (cancel_mono (ρ_ (ᘁY)).inv).mp
    simpa only [tensorLeftHomEquiv_whiskerLeft_comp_evaluation] using!
      congrArg (tensorLeftHomEquiv X (ᘁY) Y (𝟙_ D)) eq
  · have eq : η_ (ᘁY : D) Y ≫ ((ᘁb) ≫ a) ▷ Y = η_ (ᘁY : D) Y ≫ 𝟙 (ᘁY : D) ▷ Y := by
      rw [comp_whiskerRight, ← Category.assoc, coevaluation_comp_leftAdjointMate,
        id_whiskerRight, Category.comp_id]
      simpa only [tensorHom_def', Category.assoc] using! cup
    apply (cancel_epi (λ_ (ᘁY)).hom).mp
    simpa only [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight] using!
      congrArg (tensorRightHomEquiv (𝟙_ D) (ᘁY) Y X).symm eq

variable {F : C ⥤ D} [F.Monoidal] (a : F ⟶ F) [ha : NatTrans.IsMonoidal a]

/-- Every component of a monoidal endomorphism at a dualizable object
is invertible. No faithfulness, linearity or rigidity of `D` is needed. -/
theorem isIso_app (X : C) [HasRightDual X] : IsIso (a.app X) := by
  let Y := (Xᘁ : C)
  let := mapExactPairing F X Y
  have unit : a.app (𝟙_ C) = 𝟙 _ := (cancel_epi (ε F)).mp (by rw [ha.unit, Category.comp_id])
  apply isIso_of_preserves_pairing (a.app X) (a.app Y)
  · change _ ≫ μ F _ _ ≫ F.map (ε_ X Y) ≫ η F = μ F _ _ ≫ F.map (ε_ X Y) ≫ η F
    rw [← Category.assoc, ← ha.tensor, Category.assoc, ← Category.assoc (a.app _),
      ← a.naturality, unit, Category.comp_id]
  · change (ε F ≫ F.map (η_ X Y) ≫ δ F _ _) ≫ _ = ε F ≫ F.map (η_ X Y) ≫ δ F _ _
    apply (cancel_mono (μ F X Y)).mp
    rw [Category.assoc, ← ha.tensor]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.δ_μ,
      Category.comp_id, a.naturality, unit, Category.id_comp]

/-- The monoidal automorphism determined by a monoidal endomorphism
on a right rigid source. -/
def asTensorAut [RightRigidCategory C] : Aut (LaxMonoidalFunctor.of F) :=
  Aut.of (LaxMonoidalFunctor.isoOfComponents
    (fun X => @asIso D _ _ _ (a.app X) (isIso_app a X)) (fun f => a.naturality f)
    ha.unit ha.tensor)

end CatLib.Tannaka
