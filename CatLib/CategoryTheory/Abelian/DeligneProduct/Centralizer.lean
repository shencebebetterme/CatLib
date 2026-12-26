/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Generation
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Subcategory
public import CatLib.TensorCategory.Pivotal.Twist
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.FusionSubcategory
public import CatLib.TensorCategory.MugerCenterSimple
public import CatLib.TensorCategory.SubcategoryCentralizer
public import CatLib.TensorCategory.Deligne
public import CatLib.TensorCategory.Ribbon
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section
open CatLib
/-! # A non-degenerate subcategory of a braided fusion category splits off -/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace CatLib.TensorCategory

section decomposition

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [MonoidalPreadditive C] {I : Type*} {X : I → C}

/-- An object that centralizes every summand of a finite direct sum centralizes the sum. -/
theorem Centralizes.of_decomposition {V Z : C} (D : Decomposition X Z)
    (h : ∀ j, Centralizes V (X (D.idx j))) : Centralizes V Z := by
  change Pivotal.monodromy V Z = 𝟙 (V ⊗ Z)
  calc Pivotal.monodromy V Z = ∑ j, (Pivotal.monodromy V Z ≫ V ◁ D.π j) ≫ V ◁ D.ι j := by
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
        rw [← Preadditive.comp_sum, ← whiskerLeft_sum, D.total, MonoidalCategory.whiskerLeft_id,
          Category.comp_id]
    _ = ∑ j, V ◁ D.π j ≫ V ◁ D.ι j := Finset.sum_congr rfl fun j _ => by
        rw [← Pivotal.monodromy_naturality_right,
          show Pivotal.monodromy V (X (D.idx j)) = 𝟙 _ from h j, Category.comp_id]
    _ = 𝟙 (V ⊗ Z) := by
        simp only [← MonoidalCategory.whiskerLeft_comp]
        rw [← whiskerLeft_sum, D.total, MonoidalCategory.whiskerLeft_id]

end decomposition

section fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- **The factorization of a braided fusion category by a subcategory and its centralizer.**
Let `C` be a braided fusion category over `k` whose simple objects have only scalar
endomorphisms and `K` a fusion subcategory.  If the unit object is, up to isomorphism, the only
simple object of `K` that centralizes `K`, and every simple object of `C` is isomorphic to
`Y ⊗ W` with `Y` in `K` and `W` in the centralizer of `K`, then the functor `(X, Y) ↦ X ⊗ Y` on
the product of `K` and its centralizer exhibits `C` as their Deligne product. -/
theorem isDeligneProduct_tensor_centralizer_of_forall [AdmitsFusion k C]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (K : ObjectProperty C) [IsThickMonoidal K]
    (hZ : ∀ w : SimpleClass C, K w.rep → braidedCentralizer K w.rep → Nonempty (w.rep ≅ 𝟙_ C))
    (hgen : ∀ z : SimpleClass C, ∃ Y W : C, K Y ∧ braidedCentralizer K W ∧ Nonempty (z.rep ≅ Y ⊗ W)) :
    IsDeligneProduct k ((K.ι.prod (braidedCentralizer K).ι) ⋙ tensor C) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  let _ := AdmitsMultitensor.rigidCategory k C
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e1⟩ : Nonempty ((SimpleClass.of (𝟙_ C)).rep ≅ 𝟙_ C) :=
    SimpleClass.rep_iso (𝟙_ C)
  have o : HomOrthogonal fun a : SimpleClass C => a.rep := SimpleClass.homOrthogonal_out
  have hs : ∀ (i : SimpleClass C) (f : i.rep ⟶ i.rep), ∃ c : k, f = c • 𝟙 i.rep := fun i =>
    hsplit i.rep inferInstance
  have hdec : ∀ Z : C, Nonempty (Decomposition (fun a : SimpleClass C => a.rep) Z) := fun Z =>
    nonempty_decomposition_out k Z
  refine ⟨Abelian.hasFiniteBiproducts, fun A A' B B' => ?_, fun Z => ?_⟩
  · refine exists_homEquiv_tensor_of_objectProperty o hs SimpleClass.id_out_ne_zero e1 hdec K
      (braidedCentralizer K) (fun i hi hi' => ?_) ?_ ?_ A A' B B'
    · obtain ⟨e⟩ := hZ i hi hi'
      exact SimpleClass.eq_of_nonempty_rep_iso ⟨e ≪≫ e1.symm⟩
    · intro Y Y' hY hY'
      exact ⟨Y'ᘁ, ⟨inferInstance⟩, ObjectProperty.prop_tensor
        (IsThickMonoidal.prop_rightDual_of_split k K hsplit hY') hY⟩
    · intro Y Y' hY hY'
      exact ⟨Yᘁ, ⟨inferInstance⟩, centralizer_tensor hY' (centralizer_of_exactPairing hY)⟩
  · exact exists_biproduct_tensor_of_objectProperty hdec K (braidedCentralizer K) hgen Z

/-- The classes of the simple objects of a fusion subcategory `K` of a fusion category with
split simple objects form a set of indices as in the theorems on families of simple objects:
it contains the class of the unit object, it is closed under duals and under the decomposition
of tensor products, and an object whose double braiding with the representatives of these
classes is trivial lies in the centralizer of `K`. -/
theorem IsThickMonoidal.finset_simpleClass [AdmitsFusion k C]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (K : ObjectProperty C) [IsThickMonoidal K] (Kf : Finset (SimpleClass C))
    (hKf : ∀ a, a ∈ Kf ↔ K a.rep) (X' : SimpleClass C → C)
    [∀ a : SimpleClass C, ExactPairing a.rep (X' a)] (one : SimpleClass C)
    (e1 : one.rep ≅ 𝟙_ C) (dual : SimpleClass C → SimpleClass C)
    (hdual : ∀ i, Nonempty (X' i ≅ (dual i).rep)) :
    one ∈ Kf ∧ (∀ i ∈ Kf, dual i ∈ Kf) ∧
      (∀ y ∈ Kf, ∀ z ∈ Kf, ∃ D : Decomposition (fun a : SimpleClass C => a.rep) (y.rep ⊗ z.rep),
        ∀ j, D.idx j ∈ Kf) ∧
      ∀ W : C, (∀ i ∈ Kf, Pivotal.monodromy W i.rep = 𝟙 (W ⊗ i.rep)) → braidedCentralizer K W := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have hdec : ∀ Z : C, Nonempty (Decomposition (fun a : SimpleClass C => a.rep) Z) := fun Z =>
    nonempty_decomposition_out k Z
  refine ⟨(hKf one).mpr (IsThickMonoidal.prop_of_iso K e1.symm K.prop_unit),
    fun i hi => (hKf _).mpr (IsThickMonoidal.prop_of_iso K (hdual i).some
      (IsThickMonoidal.prop_rightDual_of_split k K hsplit (X := i.rep) (Y := X' i)
        ((hKf i).mp hi))),
    fun y hy z hz => ⟨(hdec _).some, fun j => (hKf _).mpr
      (K.prop_of_retract ⟨(hdec _).some.ι j, (hdec _).some.π j, (hdec _).some.ι_π j⟩
        (ObjectProperty.prop_tensor ((hKf y).mp hy) ((hKf z).mp hz)))⟩,
    fun W hW Y hY => Centralizes.of_decomposition (hdec Y).some fun j => hW _ ((hKf _).mpr
      (K.prop_of_retract ⟨(hdec Y).some.ι j, (hdec Y).some.π j, (hdec Y).some.ι_π j⟩ hY))⟩

/-- **A braided fusion category is the product of a non-degenerate subcategory and its
centralizer.**  Let `C` be a braided fusion category over `k` whose simple objects have only
scalar endomorphisms, with two-sided duals `X' a` of the representatives of the classes of
simple objects, and let `K` be a fusion subcategory, with `Kf` the finite set of the classes
of its simple objects.  Let the loop coloured `i` act on the simple object `v` by the scalar
`m v i`, and let `dR i` be the right dimension of `i`.  If the matrix of the normalised loops
`m v i / dR i` with `v`, `i` in `Kf` is invertible, then the functor `(X, Y) ↦ X ⊗ Y` on the
product of `K` and its centralizer exhibits `C` as their Deligne product, and `(y, w) ↦ y ⊗ w`
induces a bijection from the pairs of a class of simple objects in `K` and a class of simple
objects in the centralizer of `K` onto the classes of simple objects of `C`. -/
theorem isDeligneProduct_tensor_centralizer_of_encircle [AdmitsFusion k C]
    [DecidableEq (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (K : ObjectProperty C) [IsThickMonoidal K] (Kf : Finset (SimpleClass C))
    (hKf : ∀ a, a ∈ Kf ↔ K a.rep) (X' : SimpleClass C → C)
    [∀ a : SimpleClass C, ExactPairing a.rep (X' a)]
    [∀ a : SimpleClass C, ExactPairing (X' a) a.rep] (m : SimpleClass C → SimpleClass C → k)
    (hm : ∀ v i : SimpleClass C, Pivotal.encircle i.rep (X' i) v.rep = m v i • 𝟙 v.rep)
    (dR : SimpleClass C → k)
    (hdR : ∀ i : SimpleClass C, Pivotal.rightTrace i.rep (X' i) (𝟙 i.rep) = dR i • 𝟙 (𝟙_ C))
    (hKdet : IsUnit (Matrix.of fun v i : Kf => m v i / dR i).det) :
    IsDeligneProduct k ((K.ι.prod (braidedCentralizer K).ι) ⋙ tensor C) ∧
      ∃ φ : {a : SimpleClass C // K a.rep} × {a : SimpleClass C // braidedCentralizer K a.rep} ≃
          SimpleClass C,
        ∀ y w, Nonempty ((φ (y, w)).rep ≅ y.1.rep ⊗ w.1.rep) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  classical
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have hMP := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have hML := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨e1⟩ : Nonempty ((SimpleClass.of (𝟙_ C)).rep ≅ 𝟙_ C) :=
    SimpleClass.rep_iso (𝟙_ C)
  obtain ⟨dual, hdual⟩ := SimpleClass.exists_dual_of_split k hsplit X'
  have hdual' : ∀ i, Nonempty (X' i ≅ (dual i).rep) := fun i => ⟨(hdual i).some.symm⟩
  obtain ⟨hone, hKdual, hKdec, hcent⟩ := IsThickMonoidal.finset_simpleClass k hsplit K Kf
    hKf X' (SimpleClass.of (𝟙_ C)) e1 dual hdual'
  have o : HomOrthogonal fun a : SimpleClass C => a.rep := by
    obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
    exact SimpleClass.homOrthogonal_out
  have hs : ∀ (i : SimpleClass C) (f : i.rep ⟶ i.rep), ∃ c : k, f = c • 𝟙 i.rep := fun i =>
    hsplit i.rep inferInstance
  have hdec : ∀ Z : C, Nonempty (Decomposition (fun a : SimpleClass C => a.rep) Z) := fun Z =>
    nonempty_decomposition_out k Z
  obtain ⟨hZ, hgen⟩ := Pivotal.exists_iso_tensor_of_isUnit_det_encircle
    (fun a : SimpleClass C => a.rep) X' o hs SimpleClass.id_out_ne_zero hdec
    (SimpleClass.of (𝟙_ C)) e1 dual hdual' Kf hone hKdual hKdec m hm dR hdR hKdet
  refine ⟨isDeligneProduct_tensor_centralizer_of_forall k hsplit K (fun w hw hw' => ?_)
    fun z => ?_, ?_⟩
  · rw [hZ w ((hKf w).mpr hw) fun u hu => hw' _ ((hKf u).mp hu)]
    exact ⟨e1⟩
  · obtain ⟨y, hy, w, hw, he⟩ := hgen z
    exact ⟨y.rep, w.rep, (hKf y).mp hy, hcent _ hw, he⟩
  · -- the classes of the simple objects of the braidedCentralizer of `K`
    let K'f : Finset (SimpleClass C) := Finset.univ.filter fun w =>
      ∀ i ∈ Kf, Pivotal.monodromy w.rep i.rep = 𝟙 (w.rep ⊗ i.rep)
    have hK'f : ∀ w, w ∈ K'f ↔
        ∀ i ∈ Kf, Pivotal.monodromy w.rep i.rep = 𝟙 (w.rep ⊗ i.rep) := fun w => by simp [K'f]
    have hK'f' : ∀ a, a ∈ K'f ↔ braidedCentralizer K a.rep := fun a =>
      ⟨fun h => hcent _ ((hK'f a).mp h), fun h => (hK'f a).mpr fun i hi => h _ ((hKf i).mp hi)⟩
    obtain ⟨e, he⟩ := Pivotal.exists_equiv_prod_of_forall_eq_one
      (fun a : SimpleClass C => a.rep) X' o hs SimpleClass.id_out_ne_zero (fun y z => hdec _)
      (SimpleClass.of (𝟙_ C)) e1 dual hdual' Kf hKdual hKdec hZ K'f hK'f hgen
    exact ⟨((Equiv.subtypeEquivRight hKf).symm.prodCongr
      (Equiv.subtypeEquivRight hK'f').symm).trans e, fun y w => he _⟩

end fusion

end CatLib.TensorCategory
