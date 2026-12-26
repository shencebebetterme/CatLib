/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
First properties of gradings of monoidal preadditive categories by groups.
-/
public import CatLib.TensorCategory.GradedFamily
public import CatLib.TensorCategory.Graded

@[expose] public section
/-! # First properties of gradings -/

namespace CatLib.TensorCategory

namespace Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C)

/-- A decomposition of a category `C` with additive tensor product into full subcategories
indexed by `G`, each closed under finite direct sums, and compatible with the tensor product
is a grading: the unit object then has degree `1`, and each component is closed under
isomorphisms, kernels and cokernels. -/
def ofTensorAdditive [MonoidalPreadditive C] (component : G → ObjectProperty C)
    (tensor_mem : ∀ {g h : G} {X Y : C}, component g X → component h Y →
      component (g * h) (X ⊗ Y))
    (eq_zero_of_ne : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, component g X → component h Y →
      ∀ f : X ⟶ Y, f = 0)
    (exists_decomposition : ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C)
      (b : Bicone Y), (∀ i, component (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧
        Nonempty (X ≅ b.pt))
    (biproduct_mem : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, component g (Y i)) → component g b.pt) : Grading G C where
  component := component
  tensor_mem := tensor_mem
  eq_zero_of_ne := eq_zero_of_ne
  unit_mem :=
    GradedFamily.unit_mem component tensor_mem biproduct_mem eq_zero_of_ne exists_decomposition
  exists_decomposition := exists_decomposition
  biproduct_mem := biproduct_mem
  isClosedUnderIsomorphisms := GradedFamily.isClosedUnderIsomorphisms component biproduct_mem
  isClosedUnderKernels :=
    GradedFamily.isClosedUnderKernels component biproduct_mem eq_zero_of_ne exists_decomposition
  isClosedUnderCokernels :=
    GradedFamily.isClosedUnderCokernels component biproduct_mem eq_zero_of_ne
      exists_decomposition
  monoidalPreadditive := inferInstance

end Grading

end CatLib.TensorCategory
