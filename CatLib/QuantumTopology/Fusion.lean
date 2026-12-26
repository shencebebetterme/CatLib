/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:21:05 +08:00
-/
module

public import CatLib.QuantumTopology.Abelian
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import CatLib.TensorCategory.Braided.Fusion
public import Canon.Lemmas.TensorCat.EndScalar
import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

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

/-- The semisimple construction before imposing finite rank. -/
abbrev semisimpleMultitensor [p : Preadditive C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [TensorCat.IsMultitensor k C] [TensorCat.IsSemisimple C] :
    MultitensorCategory k C := by
  let : Abelian C := abelian p (TensorCat.IsLocallyFinite.abelian (k := k))
  let := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  let := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := C)
  have ss (X : C) : IsFiniteSemisimple X :=
    (semisimple_iff C X).mp (TensorCat.IsSemisimple.isSemisimpleObject X)
  let : LocallyFinite k C :=
    { hom_finite := TensorCat.IsLocallyFinite.finite_hom (k := k)
      finite_length := fun X => (ss X).hasFiniteLength }
  let : IsMultitensorCategory k C := {}
  exact MultitensorCategory.ofExisting k C

/-- This also applies to a group grading with infinitely many simple classes. -/
abbrev semisimpleTensor [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [TensorCat.IsTensor k C] [TensorCat.IsSemisimple C] :
    TensorCategory k C := by
  let := semisimpleMultitensor k C
  let : IsTensorCategory k C := { unit_scalars := TensorCat.IsTensor.unit_end (k := k) }
  exact TensorCategory.ofExisting k C

/-- Package the existential multifusion axioms using a given choice of duals. -/
abbrev multifusion [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [TensorCat.IsMultifusion k C] : MultifusionCategory k C := by
  let := semisimpleMultitensor k C
  have ss (X : C) : IsFiniteSemisimple X :=
    (semisimple_iff C X).mp (TensorCat.IsSemisimple.isSemisimpleObject X)
  let := TensorCat.SimpleClass.finite_of_isFiniteAbelian k C
  let : Finite (SimpleClass C) := Finite.of_equiv _ (labels C).symm
  exact MultifusionCategory.ofSemisimple k C ss

/-- The scalar unit axiom upgrades the same structure to a fusion category. -/
abbrev fusion [p : Preadditive C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [TensorCat.IsFusion k C] : FusionCategory k C := by
  let := multifusion k C
  let : IsFusionCategory k C :=
    { (inferInstance : IsMultifusionCategory k C) with unit_scalars := TensorCat.IsFusion.unit_end (k := k) }
  exact FusionCategory.ofExisting k C

/-- Project CatLib's chosen structures to the corresponding existence proofs. -/
theorem isMultifusion [MultifusionCategory k C] : TensorCat.IsMultifusion k C :=
  { finiteAbelian (C := C) k with
    rigid := ⟨inferInstance⟩
    monoidalPreadditiveB := inferInstance
    monoidalLinear := inferInstance
    isSemisimpleObject := fun X =>
      (semisimple_iff C X).mpr (IsMultifusionCategory.semisimple (k := k) X) }

theorem isFusion [FusionCategory k C] : TensorCat.IsFusion k C :=
  { isMultifusion k C with
    unit_end := IsFusionCategory.unit_scalars (k := k) }

variable {C} in
/-- Reading a scalar on the tensor unit does not require a braiding. -/
theorem endScalar [FusionCategory k C] (f : End (𝟙_ C)) :
    TensorCat.endScalar k f.asHom = (TensorCategory.unitEndEquiv C k).symm f := by
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  let a := (TensorCategory.unitEndEquiv C k).symm f
  have e : algebraMap k (End (𝟙_ C)) a = f :=
    (TensorCategory.unitEndEquiv C k).apply_symm_apply f
  rw [Algebra.algebraMap_eq_smul_one] at e
  exact (congrArg (TensorCat.endScalar k) (congrArg End.asHom e).symm).trans
    (TensorCat.endScalar_smul_id k (id_nonzero _) a)

end CatLib.QuantumTopology
