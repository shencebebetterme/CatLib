/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.GradedVec.Convolution
public import CatLib.Models.GradedVec.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Tensor product of finite-dimensional graded vector spaces

For any grading monoid, finite supports have finite product. In each degree
the nonzero summands of the convolution are drawn from this finite set of pairs.
Thus the graded tensor product restricts to the finite-dimensional category.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CatLib.GradedVec

universe u
variable {k G : Type u} [Field k] [Monoid G]

attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

omit [Monoid G] in
/-- A component outside the support is a zero object of vector spaces. -/
theorem isZero_of_notMem_support (X : Discrete G ⥤ ModuleCat.{u} k) {a : G}
    (ha : a ∉ support k G X) : IsZero (X.obj ⟨a⟩) :=
  ModuleCat.isZero_iff_subsingleton.mpr (not_nontrivial_iff_subsingleton.mp ha)

/-- Only pairs in the supports of both factors contribute to a homogeneous component. -/
theorem convolution_ext_of_support {X Y : Discrete G ⥤ ModuleCat.{u} k} {g : G}
    {V : ModuleCat k} {f f' : (X ⊗ Y).obj ⟨g⟩ ⟶ V}
    (h : ∀ a ∈ support k G X, ∀ b ∈ support k G Y, ∀ hab : a * b = g,
      convolutionι X Y a b g hab ≫ f = convolutionι X Y a b g hab ≫ f') : f = f' := by
  apply convolution_ext
  intro a b hab
  by_cases ha : a ∈ support k G X
  · by_cases hb : b ∈ support k G Y
    · exact h a ha b hb hab
    · exact ((tensorLeft (X.obj ⟨a⟩)).map_isZero (isZero_of_notMem_support Y hb)).eq_of_src _ _
  · exact ((tensorRight (Y.obj ⟨b⟩)).map_isZero (isZero_of_notMem_support X ha)).eq_of_src _ _

/-- Every degree in a convolution support is a product of degrees in the input supports. -/
theorem support_tensor_subset (X Y : Discrete G ⥤ ModuleCat.{u} k) :
    support k G (X ⊗ Y) ⊆ Set.image2 (· * ·) (support k G X) (support k G Y) := by
  intro g hg
  by_contra h
  have hz : IsZero ((X ⊗ Y).obj ⟨g⟩) := (IsZero.iff_id_eq_zero _).mpr <|
    convolution_ext_of_support fun a ha b hb hab ↦ (h ⟨a, ha, b, hb, hab⟩).elim
  exact not_nontrivial_iff_subsingleton.mpr (ModuleCat.isZero_iff_subsingleton.mp hz) hg

/-- Each homogeneous component is a quotient of a finite sum of finite-dimensional tensor
products. The epimorphism is induced by the inclusions for pairs in the two supports. -/
theorem finite_tensor_component (X Y : GradedVec k G) (g : G) :
    Module.Finite k ((X.obj ⊗ Y.obj).obj ⟨g⟩) := by
  classical
  let J := {p : support k G X.obj × support k G Y.obj // p.1.val * p.2.val = g}
  have := X.property.1.to_subtype
  have := Y.property.1.to_subtype
  have : Finite J := Subtype.finite
  let V (p : J) := X.obj.obj ⟨p.val.1.val⟩ ⊗ Y.obj.obj ⟨p.val.2.val⟩
  have (p : J) : Module.Finite k (V p) :=
    inferInstanceAs (Module.Finite k (TensorProduct k _ _))
  let q : ∐ V ⟶ (X.obj ⊗ Y.obj).obj ⟨g⟩ :=
    Sigma.desc (fun p ↦ convolutionι X.obj Y.obj _ _ g p.property)
  have : Epi q := ⟨fun f f' heq ↦ by
    apply convolution_ext_of_support
    intro a ha b hb hab
    let p : J := ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
    simpa [q] using congrArg (Sigma.ι V p ≫ ·) heq⟩
  have : Module.Finite k (∐ V : ModuleCat k) :=
    Module.Finite.equiv (ModuleCat.coprodIsoDirectSum V).toLinearEquiv.symm
  exact Module.Finite.of_surjective q.hom ((ModuleCat.epi_iff_surjective q).mp inferInstance)

variable (k G)

private theorem unit_finite : IsFinite k G (𝟙_ (Discrete G ⥤ ModuleCat.{u} k)) := by
  refine ⟨(Set.finite_singleton (1 : G)).subset ?_, fun g ↦ ?_⟩
  · intro g hg
    by_contra h
    exact not_nontrivial_iff_subsingleton.mpr
      (ModuleCat.isZero_iff_subsingleton.mp (convolutionUnit_isZero k G g h)) hg
  · by_cases hg : g = 1
    · subst g
      exact Module.Finite.equiv (convolutionUnitAtOne k G).toLinearEquiv.symm
    · have := ModuleCat.isZero_iff_subsingleton.mp (convolutionUnit_isZero k G g hg)
      infer_instance

/-- Finitely supported, finite-dimensional diagrams are closed under convolution and its unit. -/
theorem finiteIsMonoidal : (IsFinite k G).IsMonoidal where
  prop_unit := unit_finite k G
  prop_tensor X Y hX hY := ⟨(hX.1.image2 _ hY.1).subset (support_tensor_subset X Y),
    finite_tensor_component (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩)⟩

attribute [local instance] finiteIsMonoidal

/-- Formula (2.17) gives a monoidal category even for an infinite, noncommutative monoid. -/
instance monoidal : MonoidalCategory (GradedVec k G) :=
  @ObjectProperty.fullMonoidalSubcategory _ _ (diagramConvolution k G) _ (finiteIsMonoidal k G)

/-- The convolution tensor is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (GradedVec k G) :=
  monoidalPreadditive_of_faithful (IsFinite k G).ι

/-- The convolution tensor is linear on the degree-preserving morphisms in each variable. -/
instance monoidalLinear : MonoidalLinear k (GradedVec k G) :=
  .ofFaithful k (IsFinite k G).ι

end CatLib.GradedVec
