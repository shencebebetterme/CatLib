/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import CatLib.TensorCategory.Mat.Linear

@[expose] public section
/-! # Completion under finite direct sums -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe w v u₁ u₂ u₃ u₄

section MatLinear

variable (k : Type w) [CommRing k] (A : Type u₁) [Category.{v} A] [Preadditive A] [Linear k A]

/-- The morphisms between two objects of a linear category are the one-by-one matrices
between their images in the completion under finite direct sums. -/
def embeddingHomLinearEquiv (p q : A) :
    (p ⟶ q) ≃ₗ[k] ((Mat_.embedding A).obj p ⟶ (Mat_.embedding A).obj q) where
  toFun f := (Mat_.embedding A).map f
  invFun m := m PUnit.unit PUnit.unit
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv m := by
    ext ⟨⟩ ⟨⟩
    rfl

variable {A}

/-- Every object of the completion under finite direct sums is the direct sum of a family,
indexed by an initial segment of the natural numbers, of objects of the original
category. -/
theorem exists_bicone_embedding (M : Mat_ A) :
    ∃ (n : ℕ) (a : Fin n → A) (b : Bicone fun i => (Mat_.embedding A).obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ M) := by
  classical
  let eqv : Fin (Fintype.card M.ι) ≃ M.ι := (Fintype.equivFin M.ι).symm
  refine ⟨Fintype.card M.ι, fun i => M.X (eqv i),
    (biproduct.bicone fun j => (Mat_.embedding A).obj (M.X j)).whisker eqv, ⟨?_⟩, ⟨?_⟩⟩
  · exact (Bicone.whiskerIsBilimitIff _ eqv).symm (biproduct.isBilimit _)
  · exact (Mat_.isoBiproductEmbedding M).symm

end MatLinear

section MatLift

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [Preadditive A]
  {E : Type u₂} [Category* E] [Preadditive E] [HasFiniteBiproducts E]

/-- The extension of an additive functor to the completion under finite direct sums: Mathlib's
`Mat_.lift`, for a target whose objects may live in another universe than those of the
source. -/
@[simps]
noncomputable def matLift (F : A ⥤ E) [F.Additive] : Mat_ A ⥤ E where
  obj M := ⨁ fun i => F.obj (M.X i)
  map f := biproduct.matrix fun i j => F.map (f i j)
  map_id M := by
    ext i j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  map_comp f g := by
    ext i j
    simp [biproduct.lift_desc, Mat_.comp_apply, Functor.map_sum]

instance matLift_additive (F : A ⥤ E) [F.Additive] : (matLift F).Additive where
  map_add {M N f g} := by
    change biproduct.matrix (fun i j => F.map ((f + g) i j)) =
      biproduct.matrix (fun i j => F.map (f i j)) + biproduct.matrix fun i j => F.map (g i j)
    ext i j
    simp [Mat_.add_apply]

instance matLift_faithful (F : A ⥤ E) [F.Additive] [F.Faithful] : (matLift F).Faithful where
  map_injective {M N f g} h := by
    ext i j
    apply F.map_injective
    have h1 : biproduct.matrix (fun i j => F.map (f i j)) =
        biproduct.matrix fun i j => F.map (g i j) := h
    have h2 := congrArg (fun φ => biproduct.ι _ i ≫ φ ≫ biproduct.π _ j) h1
    simpa using h2

instance matLift_full (F : A ⥤ E) [F.Additive] [F.Full] : (matLift F).Full where
  map_surjective {M N} φ := by
    let ψ : (⨁ fun i => F.obj (M.X i)) ⟶ ⨁ fun j => F.obj (N.X j) := φ
    refine ⟨fun i j => F.preimage (biproduct.components ψ i j), ?_⟩
    change biproduct.matrix (fun i j => F.map (F.preimage (biproduct.components ψ i j))) = ψ
    simp

/-- If every object of the target is a finite direct sum of values of `F`, then the
extension of `F` to the completion under finite direct sums is essentially surjective. -/
theorem matLift_essSurj (F : A ⥤ E) [F.Additive]
    (hgen : ∀ Z : E, ∃ (n : ℕ) (a : Fin n → A) (b : Bicone fun i => F.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)) : (matLift F).EssSurj where
  mem_essImage Z := by
    obtain ⟨n, a, b, ⟨hb⟩, ⟨i⟩⟩ := hgen Z
    exact ⟨⟨Fin n, a⟩, ⟨(biproduct.uniqueUpToIso _ hb).symm ≪≫ i⟩⟩

/-- An additive functor is the restriction of its extension to the completion under finite
direct sums. -/
noncomputable def embeddingMatLiftIso (F : A ⥤ E) [F.Additive] :
    Mat_.embedding A ⋙ matLift F ≅ F :=
  NatIso.ofComponents
    (fun X =>
      { hom := biproduct.desc fun _ => 𝟙 (F.obj X)
        inv := biproduct.lift fun _ => 𝟙 (F.obj X)
        hom_inv_id := by
          change (biproduct.desc fun _ : PUnit => 𝟙 (F.obj X)) ≫
            (biproduct.lift fun _ : PUnit => 𝟙 (F.obj X)) = 𝟙 (⨁ fun _ : PUnit => F.obj X)
          ext ⟨⟩ ⟨⟩
          simp
        inv_hom_id := by
          change (biproduct.lift fun _ : PUnit => 𝟙 (F.obj X)) ≫
            (biproduct.desc fun _ : PUnit => 𝟙 (F.obj X)) = 𝟙 (F.obj X)
          simp [biproduct.lift_desc] })
    (fun {X Y} f => by
      change biproduct.matrix (fun _ _ : PUnit => F.map f) ≫
          (biproduct.desc fun _ : PUnit => 𝟙 (F.obj Y)) =
        (biproduct.desc fun _ : PUnit => 𝟙 (F.obj X)) ≫ F.map f
      ext ⟨⟩
      simp [biproduct.lift_desc])

/-- The extension of a linear functor to the completion under finite direct sums is
linear. -/
instance matLift_linear [Linear k A] [Linear k E] (F : A ⥤ E) [F.Additive] [F.Linear k] :
    (matLift F).Linear k where
  map_smul {M N} f r := by
    change biproduct.matrix (fun i j => F.map (r • f i j)) =
      r • biproduct.matrix fun i j => F.map (f i j)
    ext i j
    simp

/-- A fully faithful additive functor to a category with finite biproducts, each of whose
objects is a finite direct sum of values of the functor, extends to an equivalence from the
completion under finite direct sums of its source. -/
theorem matLift_isEquivalence (F : A ⥤ E) [F.Additive] [F.Full] [F.Faithful]
    (hgen : ∀ Z : E, ∃ (n : ℕ) (a : Fin n → A) (b : Bicone fun i => F.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)) : (matLift F).IsEquivalence :=
  have := matLift_essSurj F hgen
  {}

end MatLift

end CatLib.TensorCategory
