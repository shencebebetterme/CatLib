/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:06:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExceptionalPlaces
public import CatLib.CategoryTheory.Abelian.DeligneSimple
public import CatLib.CategoryTheory.Semisimple.Multiplicity

/-! # Word covers from a single generator

Only the chosen central generator and its designated presentation are
used to lift all the simple objects of the enveloping category. Arbitrary
objects are retracts of sums of this one word.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped CategoryTheory.Prod
attribute [local instance] FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ E] [Fintype (SimpleClass C)]
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)
local notation "J" => T.tensor.obj

theorem retract_generator (X : C) [Simple X] :
    ∃ (q : (centralGenerator C).1 ⟶ X) (i : X ⟶ (centralGenerator C).1), i ≫ q = 𝟙 X := by
  obtain ⟨i, q, hi⟩ := centralGenerator_summand (C := C) (SimpleClass.of X)
  let e := SimpleClass.repOfIso X
  exact ⟨q ≫ e.hom, e.inv ≫ i, by rw [Category.assoc, ← Category.assoc i, hi,
    Category.id_comp, Iso.inv_hom_id]⟩

/-- All simple targets have the same word cover. -/
theorem simple_generator_cover (S : E) [Simple S] :
    ∃ (q : ((J).obj ((centralGenerator C).1, mop (centralGenerator C).1)) ⟶ S) (i : S ⟶ ((J).obj ((centralGenerator C).1, mop (centralGenerator C).1))), i ≫ q = 𝟙 S := by
  obtain ⟨X, Y, _, _, ⟨e⟩⟩ := T.exists_iso_simple_pair (split_of_isAlgClosed C ℂ) S
  let : Simple (unmop Y) := simple_obj (unmopEquiv C).functor Y
  obtain ⟨p, i, hi⟩ := retract_generator X
  obtain ⟨q, j, hj⟩ := retract_generator (unmop Y)
  refine ⟨(J).map (p ×ₘ q.mop) ≫ e.hom, e.inv ≫ (J).map (i ×ₘ j.mop), ?_⟩
  rw [Category.assoc, ← Category.assoc ((J).map _), ← Functor.map_comp]
  change e.inv ≫ (J).map ((i ≫ p) ×ₘ (j ≫ q).mop) ≫ e.hom = _
  rw [hi, hj]
  change e.inv ≫ (J).map (𝟙 (X, Y)) ≫ e.hom = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

/-- The word may be taken to be a finite sum of copies of the generator
pair. No choice of half-braidings on further objects is necessary. -/
theorem generator_word_retract {Word : E → Prop} (hG : Word ((J).obj ((centralGenerator C).1, mop (centralGenerator C).1)))
    (sums : ∀ {m : ℕ} (U : Fin m → E), (∀ j, Word (U j)) → Word (⨁ U)) (X : E) :
    ∃ W, Word W ∧ ∃ q : W ⟶ X, ∃ i : X ⟶ W, i ≫ q = 𝟙 X := by
  obtain ⟨n, v, ⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := ℂ) X).exists_rep_decomposition
  let F := fun j ↦ (v j).rep
  let A := fun _ : Fin n ↦ ((J).obj ((centralGenerator C).1, mop (centralGenerator C).1))
  choose q i hi using fun j ↦ simple_generator_cover T (v j).rep
  let p := biproduct.map (f := A) (g := F) q
  let u := biproduct.map (f := F) (g := A) i
  have hu : u ≫ p = 𝟙 (⨁ F) := by
    apply biproduct.hom_ext
    intro j
    rw [Category.assoc, Category.id_comp, show p = biproduct.map q from rfl,
      biproduct.map_π, ← Category.assoc, show u = biproduct.map i from rfl, biproduct.map_π,
      Category.assoc, hi, Category.comp_id]
  exact ⟨⨁ A, sums A (fun _ ↦ hG), p ≫ e.inv, e.hom ≫ u, by
    rw [Category.assoc, ← Category.assoc u, hu, Category.id_comp, Iso.hom_inv_id]⟩

end CatLib.Frobenius
