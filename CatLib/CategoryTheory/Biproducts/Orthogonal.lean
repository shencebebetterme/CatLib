/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Products of additive categories from an orthogonal resolution

Given projections `F i` and sections `G i`, a resolution of the identity
through the `F i ⋙ G i` makes the comparison to the product an equivalence.
The maps in the resolution need not be inverses on each summand.
This criterion works for both universal properties of a bicategorical sum.
-/

@[expose] public section
namespace CategoryTheory.Functor
open Limits

universe w v v' u u'
variable {J : Type w} [Fintype J]
  {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {D : J → Type u'} [∀ j, Category.{v'} (D j)] [∀ j, Preadditive (D j)]
  (F : ∀ i, C ⥤ D i) [∀ i, (F i).Additive] (G : ∀ i, D i ⥤ C)
  (diag : ∀ i, G i ⋙ F i ≅ 𝟭 (D i))
  (off : ∀ i j, i ≠ j → ∀ X, IsZero ((F j).obj ((G i).obj X)))

include diag off in
/-- Projecting a sum of orthogonal extensions recovers one component.
No choice of biproduct in the component categories is necessary. -/
noncomputable def orthogonalComponentIso (Y : ∀ i, D i) (j : J) :
    (F j).obj (⨁ fun i => (G i).obj (Y i)) ≅ Y j := by
  classical
  let H i := (G i).obj (Y i)
  have e : (F j).obj (⨁ H) ≅ (F j).obj (H j) :=
    { hom := (F j).map (biproduct.π H j)
      inv := (F j).map (biproduct.ι H j)
      hom_inv_id := by
        rw [← map_comp, ← map_id, ← biproduct.total (f := H), map_sum]
        symm
        refine Finset.sum_eq_single j (fun i _ h => ?_) (by simp)
        rw [map_comp, (off i j h (Y i)).eq_of_tgt ((F j).map (biproduct.π H i)) 0, zero_comp]
      inv_hom_id := by rw [← map_comp, biproduct.ι_π_self, map_id] }
  exact e ≪≫ (diag j).app (Y j)
include diag off in
/-- Every family lifts by summing its orthogonal extensions. -/
theorem pi'_essSurj_of_orthogonal : (pi' F).EssSurj where
  mem_essImage Y :=
    ⟨⨁ fun i => (G i).obj (Y i), ⟨Pi.isoMk (orthogonalComponentIso F G diag off Y)⟩⟩

include diag off in
/-- The comparison is an equivalence if the orthogonal extensions
resolve the identity. Naturality of the projections suffices. -/
theorem pi'_isEquivalence_of_resolution
    (s : ∀ i, 𝟭 C ⟶ F i ⋙ G i) (r : ∀ i X, (G i).obj ((F i).obj X) ⟶ X)
    (total : ∀ X, ∑ i, (s i).app X ≫ r i X = 𝟙 X) :
    (pi' F).IsEquivalence where
  essSurj := pi'_essSurj_of_orthogonal F G diag off
  faithful := ⟨fun {X Y} a b h => by
    have expand (f : X ⟶ Y) :
        f = ∑ i, (s i).app X ≫ (G i).map ((F i).map f) ≫ r i Y := by
      conv => lhs; rw [← Category.comp_id f, ← total Y, Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (s i).naturality_assoc f _
    rw [expand a, expand b]
    exact Finset.sum_congr rfl fun i _ => by rw [show (F i).map a = (F i).map b from congrFun h i]⟩
  full := ⟨fun {X Y} f => by
    change ∀ i, (F i).obj X ⟶ (F i).obj Y at f
    have projected (i : J) (Z : C) :
        (F i).map ((s i).app Z) ≫ (F i).map (r i Z) = 𝟙 ((F i).obj Z) := by
      rw [← map_comp, ← map_id, ← total Z, map_sum]
      symm
      refine Finset.sum_eq_single i (fun j _ h => ?_) (by simp)
      rw [map_comp, (off j i h _).eq_of_tgt ((F i).map ((s j).app Z)) 0, zero_comp]
    have lift (i : J) : ∃ g : (F i).obj X ⟶ (F i).obj Y,
        (F i).map ((G i).map g) = (F i).map (r i X) ≫ f i ≫ (F i).map ((s i).app Y) := by
      have : (G i ⋙ F i).IsEquivalence := isEquivalence_of_iso (diag i).symm
      exact (G i ⋙ F i).map_surjective _
    choose g hg using lift
    refine ⟨∑ i, (s i).app X ≫ (G i).map (g i) ≫ r i Y, ?_⟩
    funext i
    change (F i).map (∑ j, (s j).app X ≫ (G j).map (g j) ≫ r j Y) = f i
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_comp, map_comp, hg, Category.assoc, reassoc_of% projected i X,
        Category.assoc, projected, Category.comp_id]
    · intro j _ h
      rw [map_comp, (off j i h _).eq_of_tgt ((F i).map ((s j).app X)) 0, zero_comp]
    · simp⟩

end CategoryTheory.Functor
