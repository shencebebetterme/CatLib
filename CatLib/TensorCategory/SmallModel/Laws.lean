/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Equivalence.Tensor
public import CatLib.TensorCategory.Existence
public import CatLib.TensorCategory.SemisimpleDirectSum
public import Mathlib.CategoryTheory.Monoidal.Transport

@[expose] public section
open CatLib
/-!
# Small models of fusion categories

A fusion category is tensor equivalent to a fusion category whose objects form a type of any
prescribed universe and whose morphisms stay in the same universe
(`CatLib.TensorCategory.exists_small_isFusion_isTensorEquivalent`). The model is the full subcategory on a
family of direct sums of simple objects, indexed by the finite families of indices of a finite
list of representatives of the simple objects, with the tensor product transported along the
inclusion (`CatLib.TensorCategory.exists_monoidalCategory_isTensorEquivalent`).
-/

universe w v v₂ u u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CatLib.TensorCategory

variable (k : Type w) [Field k]

/-- A linear category that is equivalent to a linear monoidal category by a linear functor
carries a monoidal structure for which it is tensor equivalent to it: the tensor product is
transported along the equivalence. -/
theorem exists_monoidalCategory_isTensorEquivalent {D₀ : Type u} [Category.{v₂} D₀]
    [Preadditive D₀] [Linear k D₀] {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] (F : D₀ ⥤ D) [F.IsEquivalence] [F.Additive] [F.Linear k] :
    ∃ _ : MonoidalCategory D₀, IsTensorEquivalent k D₀ D := by
  refine ⟨Monoidal.transport F.asEquivalence.symm, ?_⟩
  let _ : MonoidalCategory D₀ := Monoidal.transport F.asEquivalence.symm
  let hM : F.Monoidal :=
    (inferInstance : (Monoidal.equivalenceTransported F.asEquivalence.symm).inverse.Monoidal)
  exact ⟨F, hM, IsFaithfulExactLinear.of_isEquivalence F, inferInstance⟩

/-- A fusion category has a model whose objects form a type of any given universe: a fusion
category `D₀` with objects in `Type u` and the same universe of morphisms that is tensor
equivalent to the given one. -/
theorem exists_small_isFusion_isTensorEquivalent (D : Type u₂) [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [AdmitsFusion k D] :
    ∃ (D₀ : Type u) (_ : Category.{v} D₀) (_ : Preadditive D₀) (_ : Linear k D₀)
      (_ : MonoidalCategory D₀), AdmitsFusion k D₀ ∧ IsTensorEquivalent k D₀ D := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  have hbi : HasFiniteBiproducts D := AdmitsLocallyFinite.hasFiniteBiproducts k D
  obtain ⟨n, S, hS, hall⟩ := AdmitsFiniteAbelian.simple_representatives (k := k) (C := D)
  obtain ⟨φ, hφ⟩ : ∃ φ : ULift.{u} (Σ m : ℕ, Fin m → Fin n) → D,
      ∀ (m : ℕ) (j : Fin m → Fin n), φ ⟨⟨m, j⟩⟩ = ⨁ fun i => S (j i) :=
    ⟨fun j => ⨁ fun i : Fin j.down.1 => S (j.down.2 i), fun _ _ => rfl⟩
  have hess : (inducedFunctor φ).EssSurj := ⟨fun X => by
    obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := CatLib.HasSimpleBiproducts.decompose X
    choose j hj using fun i => hall (T i) (hT i)
    exact ⟨ULift.up ⟨m, j⟩, ⟨eqToIso (hφ m j) ≪≫ (biproduct.mapIso fun i => (hj i).some).symm ≪≫
      (biproduct.uniqueUpToIso T hb).symm ≪≫ e.symm⟩⟩⟩
  have heq : (inducedFunctor φ).IsEquivalence :=
    { faithful := inferInstance, full := inferInstance, essSurj := hess }
  obtain ⟨hmon, hFD⟩ := exists_monoidalCategory_isTensorEquivalent k (inducedFunctor φ)
  exact ⟨InducedCategory D φ, inferInstance, inferInstance, inferInstance, hmon,
    hFD.symm.isFusion, hFD⟩

end CatLib.TensorCategory
