/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:21:05 +08:00
-/
module

public import CatLib.QuantumTopology.Abelian
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import CatLib.TensorCategory.Braided.Fusion

/-! # Fusion category comparison

Use the same morphism modules, tensor product and specified duals on both
sides. None of the conversions are global instances.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] (C : Type*) [Category* C]

theorem semisimple_iff [Abelian C] (X : C) :
    TensorCat.IsSemisimpleObject X ↔ IsFiniteSemisimple X := by
  constructor
  · rintro ⟨n, V, b, h, ⟨hb⟩, ⟨e⟩⟩
    exact ⟨n, V, h, ⟨e ≪≫ biproduct.uniqueUpToIso _ hb⟩⟩
  · rintro ⟨n, V, h, he⟩
    exact ⟨n, V, biproduct.bicone V, h, ⟨biproduct.isBilimit V⟩, he⟩

/-- Package the existential fusion axioms using a given choice of duals. -/
abbrev fusion [p : Preadditive C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [TensorCat.IsFusion k C] : FusionCategory k C := by
  let : Abelian C := abelian p (TensorCat.IsLocallyFinite.abelian (k := k))
  let := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  let := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := C)
  have ss (X : C) : IsFiniteSemisimple X :=
    (semisimple_iff C X).mp (TensorCat.IsSemisimple.isSemisimpleObject X)
  let : LocallyFinite k C :=
    { hom_finite := TensorCat.IsLocallyFinite.finite_hom (k := k)
      finite_length := fun X => (ss X).hasFiniteLength }
  let : IsMultitensorCategory k C := {}
  let := MultitensorCategory.ofExisting k C
  let := TensorCat.SimpleClass.finite_of_isFiniteAbelian k C
  let : Finite (SimpleClass C) := Finite.of_equiv _ (labels C).symm
  exact FusionCategory.ofSemisimple k C ss (TensorCat.IsFusion.unit_end (k := k))

/-- Project CatLib's chosen structures to the corresponding existence proofs. -/
theorem isFusion [FusionCategory k C] : TensorCat.IsFusion k C :=
  { finiteAbelian (C := C) k with
    rigid := ⟨inferInstance⟩
    monoidalPreadditiveB := inferInstance
    monoidalLinear := inferInstance
    isSemisimpleObject := fun X =>
      (semisimple_iff C X).mpr (IsMultifusionCategory.semisimple (k := k) X)
    unit_end := IsFusionCategory.unit_scalars (k := k) }

end CatLib.QuantumTopology
