/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.BraidedAutoequivalence
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

@[expose] public section
/-! # Braided equivalences -/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CatLib.FusionCategory

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

variable (R : Type*) [Semiring R] [Preadditive C] [CategoryTheory.Linear R C]
  [Preadditive D] [CategoryTheory.Linear R D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E]
  [CategoryTheory.Linear R E]

universe w w'

variable {B : Type w} [Category.{w'} B] [MonoidalCategory B]

set_option backward.isDefEq.respectTransparency false in
/-- The quasi-inverse of a braided linear equivalence under `B` is again one. -/
theorem exists_braidedEquivalenceUnder_symm_aux {ι : B ⥤ C} {ι' : B ⥤ D} [ι.Monoidal]
    [ι'.Monoidal] (e : C ≌ D) [e.functor.Braided] [e.functor.Additive] [e.functor.Linear R]
    (i : ι ⋙ e.functor ≅ ι') [NatTrans.IsMonoidal i.hom] :
    ∃ (G : D ⥤ C) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear R) (_ : G.IsEquivalence)
      (j : ι' ⋙ G ≅ ι), NatTrans.IsMonoidal j.hom := by
  let _ := e.inverseMonoidal
  have : e.IsMonoidal := inferInstance
  let _ := CatLib.inverseBraided e
  have : NatTrans.IsMonoidal e.unitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.unit)
  let j : ι' ⋙ e.inverse ≅ ι :=
    Functor.isoWhiskerRight i.symm e.inverse ≪≫ Functor.associator ι e.functor e.inverse ≪≫
      Functor.isoWhiskerLeft ι e.unitIso.symm ≪≫ ι.rightUnitor
  refine ⟨e.inverse, CatLib.inverseBraided e, inferInstance, inferInstance, inferInstance, j, ?_⟩
  dsimp only [j, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Iso.symm_hom]
  infer_instance

/-- A braided linear equivalence under `B` has an inverse of the same kind. -/
theorem exists_braidedEquivalenceUnder_symm {ι : B ⥤ C} {ι' : B ⥤ D} [ι.Monoidal] [ι'.Monoidal]
    (F : C ⥤ D) [hb : F.Braided] [ha : F.Additive] [hl : F.Linear R] [F.IsEquivalence]
      (i : ι ⋙ F ≅ ι')
    [hi : NatTrans.IsMonoidal i.hom] :
    ∃ (G : D ⥤ C) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear R) (_ : G.IsEquivalence)
      (j : ι' ⋙ G ≅ ι), NatTrans.IsMonoidal j.hom :=
  @exists_braidedEquivalenceUnder_symm_aux C _ _ _ D _ _ _ R _ _ _ _ _ B _ _ ι ι' _ _
    F.asEquivalence hb ha hl i hi

end CatLib.FusionCategory
