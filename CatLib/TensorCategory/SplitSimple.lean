/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.SplitDimension
public import CatLib.TensorCategory.FusionRules.Laws

@[expose] public section
open CatLib
/-!
# Simple objects with scalar endomorphisms, over an arbitrary field

The lemmas of `CatLib.FusionCategory.Lemmas.Semisimple.Split`, `SplitDual` and `SplitDimension` restated for the
classes of `CatLib.TensorCategory.Existence` and the family `a ↦ a.rep` of chosen representatives of the
isomorphism classes of simple objects. The ground field `k` is arbitrary. Where the
endomorphisms of the simple objects have to be scalars, this is the explicit hypothesis
`hsplit : ∀ X, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X`, which holds over an algebraically
closed field by Schur's lemma.

* `CatLib.SimpleClass.homOrthogonal_out`: Schur's lemma for the representatives.
* `CatLib.TensorCategory.nonempty_decomposition_out`: every object of a semisimple locally finite category is
  a finite direct sum of representatives, as a `CategoryTheory.Semisimple.Decomposition`.
* `CatLib.TensorCategory.simple_unit_of_isSemisimple`: the unit object of a semisimple tensor category is
  simple (no hypothesis on the field or on the simple objects).
* `CatLib.SimpleClass.exists_dual_of_split`: a dual of a representative is isomorphic to a
  representative.
* `CatLib.SimpleClass.fusionCoeff_one_of_split`: `N_{yz}^𝟙` is `1` when `z` is the dual class
  of `y`, and `0` otherwise.
* `CatLib.TensorCategory.rightTrace_id_ne_zero_of_simple`, `CatLib.TensorCategory.leftTrace_id_ne_zero_of_simple`: the
  dimensions of a simple object, with respect to any two-sided dual, are not zero.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace CatLib.TensorCategory

section Schur

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]

/-- Schur's lemma on the chosen representatives of the classes of simple objects: there is no
non-zero morphism between the representatives of two distinct classes. -/
theorem _root_.CatLib.SimpleClass.homOrthogonal_out : HomOrthogonal (fun a : SimpleClass C => a.rep) := by
  intro a b hab
  refine ⟨fun f g => ?_⟩
  have key : ∀ h : a.rep ⟶ b.rep, h = 0 := by
    intro h
    by_contra hne
    have := isIso_of_hom_simple hne
    exact hab (SimpleClass.eq_of_nonempty_rep_iso ⟨asIso h⟩)
  rw [key f, key g]

end Schur

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The identity of the chosen representative of a class of simple objects is not zero. -/
theorem _root_.CatLib.SimpleClass.id_out_ne_zero (a : SimpleClass C) : 𝟙 a.rep ≠ 0 :=
  id_nonzero a.rep

/-- A direct sum of finitely many simple objects is a finite direct sum of chosen representatives
of classes of simple objects. -/
theorem _root_.CatLib.HasSimpleBiproduct.nonempty_decomposition {Z : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Z ≅ b.pt)) :
    Nonempty (Decomposition (fun a : SimpleClass C => a.rep) Z) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  let cls : Fin n → SimpleClass C := fun j => @SimpleClass.of C _ _ (S j) (hS j)
  have hiso : ∀ j, Nonempty ((cls j).rep ≅ S j) := fun j =>
    @SimpleClass.rep_iso C _ _ (S j) (hS j)
  let φ : ∀ j, (cls j).rep ≅ S j := fun j => Classical.choice (hiso j)
  refine ⟨⟨n, cls, fun j => (φ j).hom ≫ b.ι j ≫ e.inv, fun j => e.hom ≫ b.π j ≫ (φ j).inv,
    ?_, ?_, ?_⟩⟩
  · intro j
    simp
  · intro j j' hne
    simp [bicone_ι_π_ne_assoc b hne]
  · have htot := IsBilimit.total hb
    calc ∑ j, (e.hom ≫ b.π j ≫ (φ j).inv) ≫ (φ j).hom ≫ b.ι j ≫ e.inv
        = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 Z := by
          rw [htot]
          simp

/-- Every object of a semisimple locally finite category is a finite direct sum of chosen
representatives of classes of simple objects. -/
theorem nonempty_decomposition_out (k : Type w) [Field k] [Linear k C] [AdmitsLocallyFinite k C]
    [HasSimpleBiproducts C] (Z : C) : Nonempty (Decomposition (fun a : SimpleClass C => a.rep) Z) :=
  HasSimpleBiproduct.nonempty_decomposition (CatLib.HasSimpleBiproducts.decompose Z)

end Preadditive

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If the structure map `k → End X` is surjective, every endomorphism of `X` is a scalar
multiple of the identity. -/
theorem exists_eq_smul_id_of_surjective_algebraMap {X : C}
    (h : Function.Surjective (algebraMap k (End X))) (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X := by
  obtain ⟨c, hc⟩ := h (End.of f)
  rw [Algebra.algebraMap_eq_smul_one] at hc
  exact ⟨c, congrArg End.asHom hc.symm⟩

/-- If the structure map `k → End X` is injective, the identity of `X` is not zero. -/
theorem id_ne_zero_of_injective_algebraMap {X : C}
    (h : Function.Injective (algebraMap k (End X))) : 𝟙 X ≠ 0 := by
  intro h0
  have h1 : algebraMap k (End X) 1 = algebraMap k (End X) 0 := by
    rw [map_one, map_zero]
    exact End.ext h0
  exact one_ne_zero (h h1)

end Linear

section Tensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

include k in
/-- The unit object of a semisimple tensor category (for instance a fusion category) over any
field is simple. -/
theorem simple_unit_of_isSemisimple [AdmitsTensor k C] [HasSimpleBiproducts C] : Simple (𝟙_ C) := by
  have hend := AdmitsTensor.unit_scalars (k := k) (C := C)
  obtain ⟨D⟩ := nonempty_decomposition_out k (𝟙_ C)
  obtain ⟨a, ⟨e⟩⟩ := D.exists_iso_of_scalarEnd (k := k)
    (exists_eq_smul_id_of_surjective_algebraMap hend.2)
    (id_ne_zero_of_injective_algebraMap hend.1) SimpleClass.id_out_ne_zero
  exact Simple.of_iso e

end Tensor

section Multitensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsMultitensor k C]

/-- In a semisimple multitensor category whose simple objects have scalar endomorphisms, a dual
of a representative of a class of simple objects is isomorphic to the representative of a
class. -/
theorem _root_.CatLib.SimpleClass.exists_dual_of_split [HasSimpleBiproducts C]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (D : SimpleClass C → C) [∀ a : SimpleClass C, ExactPairing a.rep (D a)] :
    ∃ dual : SimpleClass C → SimpleClass C, ∀ a, Nonempty ((dual a).rep ≅ D a) := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨σ, hσ⟩ := exists_dualIndex (k := k) (X := fun a : SimpleClass C => a.rep) (X' := D)
    (fun a => hsplit a.rep inferInstance) SimpleClass.id_out_ne_zero
    (fun a => nonempty_decomposition_out k (D a))
  exact ⟨σ, fun a => ⟨(hσ a).some.symm⟩⟩

/-- In a multitensor category whose simple objects have scalar endomorphisms, the unit class
occurs in the product of the classes `y` and `z` once if `z` is the dual class of `y`, and not
at all otherwise. -/
theorem _root_.CatLib.SimpleClass.fusionCoeff_one_of_split [DecidableEq (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (one : SimpleClass C) (hone : Nonempty (one.rep ≅ 𝟙_ C))
    (dual : SimpleClass C → SimpleClass C) (D : SimpleClass C → C)
    [∀ a : SimpleClass C, ExactPairing a.rep (D a)]
    (hdual : ∀ a, Nonempty ((dual a).rep ≅ D a)) (y z : SimpleClass C) :
    fusionMultiplicity k y.rep z.rep one.rep = if z = dual y then 1 else 0 := by
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e⟩ := hone
  rw [fusionCoeff_congr k (Iso.refl y.rep) (Iso.refl z.rep) e]
  exact finrank_unit_hom_tensor_family (k := k) (X := fun a : SimpleClass C => a.rep) (X' := D)
    SimpleClass.homOrthogonal_out (fun a => hsplit a.rep inferInstance)
    SimpleClass.id_out_ne_zero dual (fun a => ⟨(hdual a).some.symm⟩) y z

end Multitensor

section Dimension

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsTensor k C] [HasSimpleBiproducts C]

/-- In a semisimple tensor category whose simple objects have scalar endomorphisms, the right
dimension of a simple object with respect to a two-sided dual is not zero. -/
theorem rightTrace_id_ne_zero_of_simple
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (X X' : C) [Simple X] [ExactPairing X X'] [ExactPairing X' X] :
    Pivotal.rightTrace X X' (𝟙 X) ≠ 0 := by
  have hunit : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨D⟩ := nonempty_decomposition_out k (X ⊗ X')
  obtain ⟨e⟩ := SimpleClass.rep_iso (𝟙_ C)
  exact Pivotal.rightTrace_id_ne_zero (k := k) SimpleClass.homOrthogonal_out
    (fun a => hsplit a.rep inferInstance) SimpleClass.id_out_ne_zero e X X'
    (hsplit X inferInstance) (id_nonzero X) D

/-- In a semisimple tensor category whose simple objects have scalar endomorphisms, the left
dimension of a simple object with respect to a two-sided dual is not zero. -/
theorem leftTrace_id_ne_zero_of_simple
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (X X' : C) [Simple X] [ExactPairing X X'] [ExactPairing X' X] :
    Pivotal.leftTrace X X' (𝟙 X) ≠ 0 := by
  have hunit : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨D⟩ := nonempty_decomposition_out k (X' ⊗ X)
  obtain ⟨e⟩ := SimpleClass.rep_iso (𝟙_ C)
  exact Pivotal.leftTrace_id_ne_zero (k := k) SimpleClass.homOrthogonal_out
    (fun a => hsplit a.rep inferInstance) SimpleClass.id_out_ne_zero e X X'
    (hsplit X inferInstance) (id_nonzero X) D

end Dimension

end CatLib.TensorCategory
