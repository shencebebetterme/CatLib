/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

@[expose] public section
/-! # Tensors of morphisms and the completion under finite direct sums -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v u₁ u₂ u₃ u₄

section TensorComp

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]

/-- The tensor of two identities is a left unit for the composition of tensors of
morphisms. -/
theorem map₂_comp_id_left {X X' : C} {Y Y' : D} (t : (X ⟶ X') ⊗[k] (Y ⟶ Y')) :
    TensorProduct.map₂ (Linear.comp X X X') (Linear.comp Y Y Y') (𝟙 X ⊗ₜ[k] 𝟙 Y) t = t := by
  induction t using TensorProduct.inductionOn with
  | tmul f g => simp
  | add s t hs ht => rw [map_add, hs, ht]

/-- The tensor of two identities is a right unit for the composition of tensors of
morphisms. -/
theorem map₂_comp_id_right {X X' : C} {Y Y' : D} (t : (X ⟶ X') ⊗[k] (Y ⟶ Y')) :
    TensorProduct.map₂ (Linear.comp X X' X') (Linear.comp Y Y' Y') t (𝟙 X' ⊗ₜ[k] 𝟙 Y') = t := by
  induction t using TensorProduct.inductionOn with
  | tmul f g => simp
  | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht]

/-- The composition of tensors of morphisms is associative. -/
theorem map₂_comp_assoc {X₀ X₁ X₂ X₃ : C} {Y₀ Y₁ Y₂ Y₃ : D}
    (s : (X₀ ⟶ X₁) ⊗[k] (Y₀ ⟶ Y₁)) (t : (X₁ ⟶ X₂) ⊗[k] (Y₁ ⟶ Y₂))
    (u : (X₂ ⟶ X₃) ⊗[k] (Y₂ ⟶ Y₃)) :
    TensorProduct.map₂ (Linear.comp X₀ X₂ X₃) (Linear.comp Y₀ Y₂ Y₃)
        (TensorProduct.map₂ (Linear.comp X₀ X₁ X₂) (Linear.comp Y₀ Y₁ Y₂) s t) u =
      TensorProduct.map₂ (Linear.comp X₀ X₁ X₃) (Linear.comp Y₀ Y₁ Y₃) s
        (TensorProduct.map₂ (Linear.comp X₁ X₂ X₃) (Linear.comp Y₁ Y₂ Y₃) t u) := by
  induction s using TensorProduct.inductionOn with
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | tmul f g =>
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
    | tmul f' g' =>
      induction u using TensorProduct.inductionOn with
      | add u u' hu hu' => simp only [map_add, hu, hu']
      | tmul f'' g'' => simp

/-- A functor of two variables that is linear on the tensor products of morphism spaces
sends the composition of tensors of morphisms to the composition of the target. -/
theorem map_map₂_comp_of_tmul {T : C × D ⥤ E} {X₀ X₁ X₂ : C} {Y₀ Y₁ Y₂ : D}
    (e₀₁ : ((X₀ ⟶ X₁) ⊗[k] (Y₀ ⟶ Y₁)) →ₗ[k] (T.obj (X₀, Y₀) ⟶ T.obj (X₁, Y₁)))
    (h₀₁ : ∀ (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁), e₀₁ (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (e₁₂ : ((X₁ ⟶ X₂) ⊗[k] (Y₁ ⟶ Y₂)) →ₗ[k] (T.obj (X₁, Y₁) ⟶ T.obj (X₂, Y₂)))
    (h₁₂ : ∀ (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂), e₁₂ (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (e₀₂ : ((X₀ ⟶ X₂) ⊗[k] (Y₀ ⟶ Y₂)) →ₗ[k] (T.obj (X₀, Y₀) ⟶ T.obj (X₂, Y₂)))
    (h₀₂ : ∀ (f : X₀ ⟶ X₂) (g : Y₀ ⟶ Y₂), e₀₂ (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (s : (X₀ ⟶ X₁) ⊗[k] (Y₀ ⟶ Y₁)) (t : (X₁ ⟶ X₂) ⊗[k] (Y₁ ⟶ Y₂)) :
    e₀₂ (TensorProduct.map₂ (Linear.comp X₀ X₁ X₂) (Linear.comp Y₀ Y₁ Y₂) s t) =
      e₀₁ s ≫ e₁₂ t := by
  induction s using TensorProduct.inductionOn with
  | add s s' hs hs' =>
    simp only [map_add, LinearMap.add_apply, hs, hs', Preadditive.add_comp]
  | tmul f g =>
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [map_add, ht, ht', Preadditive.comp_add]
    | tmul f' g' =>
      rw [TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, h₀₁, h₁₂, h₀₂, ← T.map_comp]
      rfl

end TensorComp

section MatLinear

variable (k : Type w) [CommRing k] (A : Type u₁) [Category.{v} A] [Preadditive A] [Linear k A]

/-- The completion under finite direct sums of a `k`-linear category is `k`-linear: the
scalars act on each entry of a matrix of morphisms. -/
@[instance_reducible]
def matCompletionLinear : Linear k (Mat_ A) where
  homModule M N := inferInstanceAs (Module k (∀ (i : M.ι) (j : N.ι), M.X i ⟶ N.X j))
  smul_comp M N K r f g := by
    ext i j
    change ∑ l : N.ι, (r • f i l) ≫ g l j = r • ∑ l : N.ι, f i l ≫ g l j
    simp [Finset.smul_sum]
  comp_smul M N K f r g := by
    ext i j
    change ∑ l : N.ι, f i l ≫ (r • g l j) = r • ∑ l : N.ι, f i l ≫ g l j
    simp [Finset.smul_sum]

attribute [local instance] matCompletionLinear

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
  {E : Type u₂} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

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

attribute [local instance] matCompletionLinear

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
