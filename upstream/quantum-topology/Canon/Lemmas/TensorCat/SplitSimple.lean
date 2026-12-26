/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.Semisimple.SplitDimension
public import Canon.Lemmas.TensorCat.SimpleClass
public import Canon.Lemmas.TensorCat.SimpleDual

@[expose] public section
/-! # Simple objects with scalar endomorphisms, over an arbitrary field -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

section Schur

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]

/-- Schur's lemma on the chosen representatives of the classes of simple objects: there is no
non-zero morphism between the representatives of two distinct classes. -/
theorem SimpleClass.homOrthogonal_out : HomOrthogonal (fun a : SimpleClass C => a.out) := by
  intro a b hab
  refine ⟨fun f g => ?_⟩
  have key : ∀ h : a.out ⟶ b.out, h = 0 := by
    intro h
    by_contra hne
    have := isIso_of_hom_simple hne
    exact hab (SimpleClass.eq_of_nonempty_out_iso ⟨asIso h⟩)
  rw [key f, key g]

end Schur

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The identity of the chosen representative of a class of simple objects is not zero. -/
theorem SimpleClass.id_out_ne_zero (a : SimpleClass C) : 𝟙 a.out ≠ 0 :=
  id_nonzero a.out

/-- A direct sum of finitely many simple objects is a finite direct sum of chosen representatives
of classes of simple objects. -/
theorem IsSemisimpleObject.nonempty_decomposition {Z : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Z ≅ b.pt)) :
    Nonempty (Decomposition (fun a : SimpleClass C => a.out) Z) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  let cls : Fin n → SimpleClass C := fun j => @SimpleClass.mk C _ _ (S j) (hS j)
  have hiso : ∀ j, Nonempty ((cls j).out ≅ S j) := fun j =>
    @SimpleClass.nonempty_out_mk_iso C _ _ (S j) (hS j)
  let φ : ∀ j, (cls j).out ≅ S j := fun j => Classical.choice (hiso j)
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
theorem nonempty_decomposition_out (k : Type w) [Field k] [Linear k C] [IsLocallyFinite k C]
    [IsSemisimple C] (Z : C) : Nonempty (Decomposition (fun a : SimpleClass C => a.out) Z) :=
  IsSemisimpleObject.nonempty_decomposition (exists_bicone_simple k Z)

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
theorem simple_unit_of_isSemisimple [IsTensor k C] [IsSemisimple C] : Simple (𝟙_ C) := by
  have hend := IsTensor.unit_end (k := k) (C := C)
  obtain ⟨D⟩ := nonempty_decomposition_out k (𝟙_ C)
  obtain ⟨a, ⟨e⟩⟩ := D.exists_iso_of_scalarEnd (k := k)
    (exists_eq_smul_id_of_surjective_algebraMap hend.2)
    (id_ne_zero_of_injective_algebraMap hend.1) SimpleClass.id_out_ne_zero
  exact Simple.of_iso e

end Tensor

section Multitensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C]

/-- In a semisimple multitensor category whose simple objects have scalar endomorphisms, a dual
of a representative of a class of simple objects is isomorphic to the representative of a
class. -/
theorem SimpleClass.exists_dual_of_split [IsSemisimple C]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (D : SimpleClass C → C) [∀ a : SimpleClass C, ExactPairing a.out (D a)] :
    ∃ dual : SimpleClass C → SimpleClass C, ∀ a, Nonempty ((dual a).out ≅ D a) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨σ, hσ⟩ := exists_dualIndex (k := k) (X := fun a : SimpleClass C => a.out) (X' := D)
    (fun a => hsplit a.out inferInstance) SimpleClass.id_out_ne_zero
    (fun a => nonempty_decomposition_out k (D a))
  exact ⟨σ, fun a => ⟨(hσ a).some.symm⟩⟩

end Multitensor

section Dimension

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsTensor k C] [IsSemisimple C]

/-- In a semisimple tensor category whose simple objects have scalar endomorphisms, the right
dimension of a simple object with respect to a two-sided dual is not zero. -/
theorem rightTrace_id_ne_zero_of_simple
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (X X' : C) [Simple X] [ExactPairing X X'] [ExactPairing X' X] :
    Pivotal.rightTrace X X' (𝟙 X) ≠ 0 := by
  have hunit : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨D⟩ := nonempty_decomposition_out k (X ⊗ X')
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  exact Pivotal.rightTrace_id_ne_zero (k := k) SimpleClass.homOrthogonal_out
    (fun a => hsplit a.out inferInstance) SimpleClass.id_out_ne_zero e X X'
    (hsplit X inferInstance) (id_nonzero X) D

end Dimension

end TensorCat
