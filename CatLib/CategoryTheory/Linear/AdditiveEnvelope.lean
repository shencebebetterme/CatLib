/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 17:42:02 +08:00
-/
module

public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Linear functors on the additive envelope

The matrix category inherits scalar multiplication entry by entry. Restricting
additive functors to singleton matrices determines all their natural transformations.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CatLib.AdditiveEnvelope

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]

instance (R : Type*) [Semiring R] [Linear R C] : Linear R (Mat_ C) where
  homModule M N := inferInstanceAs (Module R (∀ i j, M.X i ⟶ N.X j))
  smul_comp M N K r f g := by
    ext i j
    change (∑ t, (r • f i t) ≫ g t j) = r • ∑ t, f i t ≫ g t j
    simp [Finset.smul_sum]
  comp_smul M N K f r g := by
    ext i j
    change (∑ t, f i t ≫ (r • g t j)) = r • ∑ t, f i t ≫ g t j
    simp [Finset.smul_sum]

instance (R : Type*) [Semiring R] [Linear R C] : (Mat_.embedding C).Linear R where
  map_smul _ _ := rfl

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]

instance (R : Type*) [Semiring R] [Linear R C] [Linear R A] (F : C ⥤ A)
    [F.Additive] [F.Linear R] : (Mat_.lift F).Linear R where
  map_smul {M N} f r := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    change (_ ≫ biproduct.matrix (fun i j => F.map (r • f i j))) ≫ _ =
      (_ ≫ (r • biproduct.matrix (fun i j => F.map (f i j)))) ≫ _
    simp

variable {F G : Mat_ C ⥤ A} [F.Additive] [G.Additive]

/-- On a finite direct sum the component is the direct sum of the prescribed components. -/
def extendNatTrans (α : Mat_.embedding C ⋙ F ⟶ Mat_.embedding C ⋙ G) : F ⟶ G where
  app M := (Mat_.additiveObjIsoBiproduct F M).hom ≫
    biproduct.map (f := fun i => F.obj ((Mat_.embedding C).obj (M.X i)))
      (g := fun i => G.obj ((Mat_.embedding C).obj (M.X i))) (fun i => α.app (M.X i)) ≫
        (Mat_.additiveObjIsoBiproduct G M).inv
  naturality {M N} f := by
    simp only [Mat_.additiveObjIsoBiproduct_naturality_assoc, Category.assoc,
      Mat_.additiveObjIsoBiproduct_naturality', biproduct.matrix_map_assoc,
      biproduct.map_matrix_assoc]
    congr 3
    funext i j
    exact α.naturality (f i j)

private theorem extendNatTrans_π (α : Mat_.embedding C ⋙ F ⟶ Mat_.embedding C ⋙ G)
    (M : Mat_ C) (i : M.ι) :
    (extendNatTrans α).app M ≫ (Mat_.additiveObjIsoBiproduct G M).hom ≫ biproduct.π _ i =
      F.map (M.isoBiproductEmbedding.hom ≫ biproduct.π _ i) ≫ α.app (M.X i) := by
  simp only [extendNatTrans, Category.assoc, Iso.inv_hom_id_assoc, biproduct.map_π,
    Mat_.additiveObjIsoBiproduct_hom_π_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem extendNatTrans_singleton (α : Mat_.embedding C ⋙ F ⟶ Mat_.embedding C ⋙ G)
    (X : C) : (extendNatTrans α).app ((Mat_.embedding C).obj X) = α.app X := by
  let M := (Mat_.embedding C).obj X
  have proj (i : M.ι) : M.isoBiproductEmbedding.hom ≫
      biproduct.π (fun j : M.ι => (Mat_.embedding C).obj (M.X j)) i = 𝟙 M := by
    rw [Mat_.isoBiproductEmbedding_hom, biproduct.lift_π]
    cases i
    ext ⟨⟩ ⟨⟩
    simp
  apply (cancel_mono (Mat_.additiveObjIsoBiproduct G M).hom).mp
  apply biproduct.hom_ext
  intro i
  rw [Category.assoc, Category.assoc, extendNatTrans_π α M,
    Mat_.additiveObjIsoBiproduct_hom_π, proj i, F.map_id, G.map_id, Category.comp_id, Category.id_comp]
  rfl

/-- Restriction along the embedding of singleton matrices is bijective on transformations. -/
theorem existsUnique_natTrans (α : Mat_.embedding C ⋙ F ⟶ Mat_.embedding C ⋙ G) :
    ∃! β : F ⟶ G, Functor.whiskerLeft (Mat_.embedding C) β = α := by
  refine ⟨extendNatTrans α, NatTrans.ext (funext (extendNatTrans_singleton α)), ?_⟩
  intro β h
  ext M
  apply (cancel_mono (Mat_.additiveObjIsoBiproduct G M).hom).mp
  apply biproduct.hom_ext
  intro i
  have hi := congrArg (fun t => NatTrans.app t (M.X i)) h
  change β.app ((Mat_.embedding C).obj (M.X i)) = α.app (M.X i) at hi
  rw [Category.assoc, Category.assoc, extendNatTrans_π, Mat_.additiveObjIsoBiproduct_hom_π]
  rw [← β.naturality, hi]

variable (J : C ⥤ A) [J.Additive]

/-- A fully faithful functor stays fully faithful on formal finite sums. -/
def fullyFaithfulLift (h : J.FullyFaithful) : (Mat_.lift J).FullyFaithful where
  preimage f i j := h.preimage (biproduct.components f i j)
  map_preimage f := by
    apply biproduct.matrixEquiv.injective
    funext i j
    exact (biproduct.matrix_components _ i j).trans (h.map_preimage _)
  preimage_map f := by
    ext i j
    exact (congrArg h.preimage (biproduct.matrix_components _ i j)).trans (h.preimage_map _)

/-- An additive category generated under finite sums by the image of a fully faithful
functor is equivalent to the additive envelope of its domain. -/
def equivalenceOfGenerators (h : J.FullyFaithful)
    (gen : ∀ X : A, ∃ (n : ℕ) (s : Fin n → C), Nonempty ((⨁ fun i => J.obj (s i)) ≅ X)) :
    Mat_ C ≌ A := by
  letI := (fullyFaithfulLift J h).full
  letI := (fullyFaithfulLift J h).faithful
  letI : (Mat_.lift J).EssSurj := ⟨fun X => by
    obtain ⟨n, s, e⟩ := gen X
    exact ⟨⟨Fin n, s⟩, e⟩⟩
  letI : (Mat_.lift J).IsEquivalence := {}
  exact (Mat_.lift J).asEquivalence

end CatLib.AdditiveEnvelope
