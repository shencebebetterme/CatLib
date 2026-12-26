/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The sum over the simple classes of a fusion category of the products of the two quantum
dimensions is not zero.
-/
public import CatLib.FusionCategory.Dimension.SquaredNorm.Rescale
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.SplitSimple
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.TensorCategory.Pivotal.Chosen

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Quantum traces of isomorphisms with the double dual, in a fusion category -/

open CategoryTheory MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section CommonValue

variable {ι : Sort*} {α : Type*} [Zero α]

omit [Zero α] in
/-- A family that takes at every index the value it takes at `i` has a single value. -/
theorem exists_range_eq_singleton_of_forall (f : ι → α) (i : ι) (h : ∀ j, f j = f i) :
    ∃ c : α, Set.range f = {c} := by
  refine ⟨f i, ?_⟩
  ext c
  constructor
  · rintro ⟨j, rfl⟩
    exact h j
  · rintro rfl
    exact ⟨i, rfl⟩

omit [Zero α] in
/-- The single value of a family is its value at any index. -/
theorem choose_eq_of_range_eq_singleton (f : ι → α) (i : ι)
    (hex : ∃ c : α, Set.range f = {c}) : hex.choose = f i := by
  have hi : f i ∈ Set.range f := ⟨i, rfl⟩
  rw [hex.choose_spec] at hi
  exact hi.symm

open Classical in
/-- The common value of a family, with default `0`: if the family takes at every index the
value it takes at `i`, the common value is that one. -/
theorem dite_range_eq_singleton_of_forall (f : ι → α) (i : ι) (h : ∀ j, f j = f i) :
    (if h : ∃ c : α, Set.range f = {c} then h.choose else 0) = f i := by
  have hex : ∃ c : α, Set.range f = {c} := exists_range_eq_singleton_of_forall f i h
  rw [dite_eq_left hex]
  exact choose_eq_of_range_eq_singleton f i hex

end CommonValue

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The quantum trace of `ψ : X ≅ Xᘁᘁ` is the right trace of `𝟙 X` for the two-sided dual
`Xᘁ` whose second pairing is given by `ψ`. -/
theorem quantumTrace_hom_eq_rightTrace {X : C} (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    quantumTraceToDoubleDual ψ.hom =
      @Pivotal.rightTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight ψ) (𝟙 X) := by
  unfold Pivotal.rightTrace quantumTraceToDoubleDual leftQuantumTrace
  change _ = η_ X (Xᘁ : C) ≫ 𝟙 X ▷ (Xᘁ : C) ≫ ψ.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
  simp

/-- The quantum trace of the dual of the inverse of `ψ : X ≅ Xᘁᘁ` is the left trace of `𝟙 X`
for the two-sided dual `Xᘁ` whose second pairing is given by `ψ`. -/
theorem quantumTrace_mate_inv_eq_leftTrace {X : C} (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    quantumTraceToDoubleDual (ψ.invᘁ) =
      @Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight ψ) (𝟙 X) := by
  unfold Pivotal.leftTrace quantumTraceToDoubleDual leftQuantumTrace
  change _ = (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv) ≫ (Xᘁ : C) ◁ 𝟙 X ≫ ε_ X (Xᘁ : C)
  rw [rightAdjointMate_comp_evaluation]
  simp

end Pairing

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [AdmitsFusion k C]

omit [IsAlgClosed k] in
include k in
/-- In a fusion category over any field, a simple object `X` is isomorphic to its double dual:
`Xᘁᘁ` is a right dual and `X` is a left dual of the simple object `Xᘁ`. -/
theorem nonempty_iso_rightDual_rightDual (X : C) [Simple X] :
    Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) := by
  have : Simple (Xᘁ : C) := AdmitsMultitensor.simple_of_exactPairing k X (Xᘁ : C)
  obtain ⟨e⟩ := AdmitsMultifusion.nonempty_iso_of_exactPairing k (Xᘁ : C) ((Xᘁ : C)ᘁ : C) X
  exact ⟨e.symm⟩

omit [RightRigidCategory C] in
include k in
/-- In a fusion category over an algebraically closed field, simple objects are split. -/
theorem isSplit_of_simple (X : C) [Simple X] : HasScalarEnd k X :=
  HasScalarEnd.of_bijective (AdmitsLocallyFinite.bijective_algebraMap_end k X)

omit [IsAlgClosed k] [RightRigidCategory C] in
/-- In a fusion category the unit object is split. -/
theorem isSplit_unit : HasScalarEnd k (𝟙_ C) :=
  HasScalarEnd.of_bijective (AdmitsTensor.unit_scalars (k := k) (C := C))

omit [IsAlgClosed k] in
/-- **Independence of the choices.** In a fusion category over any field, the scalar `d₊ d₋`,
with `d₊` the quantum trace of `ψ : X ≅ Xᘁᘁ` and `d₋` that of the dual of `ψ⁻¹`, is the same
for isomorphic objects and any such isomorphisms, if the endomorphisms of the objects are
scalars. -/
theorem endScalar_quantumTrace_mul_eq_of_iso_of_isSplit {X X₂ : C}
    (hX : HasScalarEnd k X) (e : X ≅ X₂) (ψ : X ≅ ((Xᘁ : C)ᘁ : C))
    (ψ₂ : X₂ ≅ ((X₂ᘁ : C)ᘁ : C)) :
    endScalar k (quantumTraceToDoubleDual ψ₂.hom) * endScalar k (quantumTraceToDoubleDual (ψ₂.invᘁ)) =
      endScalar k (quantumTraceToDoubleDual ψ.hom) * endScalar k (quantumTraceToDoubleDual (ψ.invᘁ)) := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 : HasScalarEnd k (𝟙_ C) := isSplit_unit k
  rw [quantumTrace_hom_eq_rightTrace, quantumTrace_mate_inv_eq_leftTrace,
    quantumTrace_hom_eq_rightTrace, quantumTrace_mate_inv_eq_leftTrace]
  exact @SquaredNorm.rightTrace_mul_leftTrace_eq_of_iso k _ C _ _ _ _ _ _ X (Xᘁ : C) X₂ (X₂ᘁ : C)
    _ (exactPairingCongrRight ψ) _ (exactPairingCongrRight ψ₂) hX h1 e

/-- In a fusion category over an algebraically closed field, the scalar `d₊ d₋`, with `d₊` the
quantum trace of `ψ : X ≅ Xᘁᘁ` and `d₋` that of the dual of `ψ⁻¹`, is the same for isomorphic
simple objects and any such isomorphisms. -/
theorem endScalar_quantumTrace_mul_eq_of_iso {X X₂ : C} [Simple X] (e : X ≅ X₂)
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (ψ₂ : X₂ ≅ ((X₂ᘁ : C)ᘁ : C)) :
    endScalar k (quantumTraceToDoubleDual ψ₂.hom) * endScalar k (quantumTraceToDoubleDual (ψ₂.invᘁ)) =
      endScalar k (quantumTraceToDoubleDual ψ.hom) * endScalar k (quantumTraceToDoubleDual (ψ.invᘁ)) :=
  endScalar_quantumTrace_mul_eq_of_iso_of_isSplit k (isSplit_of_simple k X) e ψ ψ₂

/-- In a fusion category over an algebraically closed field, the scalar `d₊ d₋` of a simple
object `X`, with `d₊` the quantum trace of `ψ : X ≅ Xᘁᘁ` and `d₋` that of the dual of `ψ⁻¹`,
is the product of the right and the left trace of the identity for any two-sided dual of any
object isomorphic to `X`. -/
theorem endScalar_quantumTrace_mul_eq_trace_mul {X X₂ Y₂ : C} [Simple X] [ExactPairing X₂ Y₂]
    [ExactPairing Y₂ X₂] (e : X ≅ X₂) (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    endScalar k (quantumTraceToDoubleDual ψ.hom) * endScalar k (quantumTraceToDoubleDual (ψ.invᘁ)) =
      endScalar k (Pivotal.rightTrace X₂ Y₂ (𝟙 X₂)) *
        endScalar k (Pivotal.leftTrace X₂ Y₂ (𝟙 X₂)) := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 : HasScalarEnd k (𝟙_ C) := isSplit_unit k
  have hX : HasScalarEnd k X := isSplit_of_simple k X
  rw [quantumTrace_hom_eq_rightTrace, quantumTrace_mate_inv_eq_leftTrace]
  exact (@SquaredNorm.rightTrace_mul_leftTrace_eq_of_iso k _ C _ _ _ _ _ _ X (Xᘁ : C) X₂ Y₂
    _ (exactPairingCongrRight ψ) _ _ hX h1 e).symm

omit [IsAlgClosed k] in
/-- In a fusion category the scalar `d₊ d₋` of an object `X` with `X ⊗ Xᘁ ≅ 𝟙`, computed with
any isomorphism `ψ : X ≅ Xᘁᘁ`, is `1`. -/
theorem endScalar_quantumTrace_mul_eq_one_of_iso_unit {X : C} (ψ : X ≅ ((Xᘁ : C)ᘁ : C))
    (u : X ⊗ (Xᘁ : C) ≅ 𝟙_ C) :
    endScalar k (quantumTraceToDoubleDual ψ.hom) * endScalar k (quantumTraceToDoubleDual (ψ.invᘁ)) = 1 := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 : HasScalarEnd k (𝟙_ C) := isSplit_unit k
  rw [quantumTrace_hom_eq_rightTrace, quantumTrace_mate_inv_eq_leftTrace]
  exact @SquaredNorm.rightTrace_mul_leftTrace_eq_one_of_iso_unit k _ C _ _ _ _ _ _ X (Xᘁ : C)
    _ (exactPairingCongrRight ψ) h1 u

omit [IsAlgClosed k] in
/-- In a fusion category the scalar `d₊ d₋` of an invertible object, computed with any
isomorphism `ψ : X ≅ Xᘁᘁ`, is `1`. -/
theorem endScalar_quantumTrace_mul_eq_one_of_isInvertible {X : C} (hX : CatLib.IsTensorInvertible X)
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    endScalar k (quantumTraceToDoubleDual ψ.hom) * endScalar k (quantumTraceToDoubleDual (ψ.invᘁ)) = 1 := by
  obtain ⟨Y, P, _, hη⟩ := hX.exists_exactPairing
  exact endScalar_quantumTrace_mul_eq_one_of_iso_unit k ψ
    (whiskerLeftIso X (rightDualIso inferInstance P) ≪≫ (asIso (η_ X Y)).symm)

/-- In a fusion category over an algebraically closed field, the two quantum traces attached to
an isomorphism of a simple object with its double dual are not zero. -/
theorem endScalar_quantumTrace_mul_ne_zero {X : C} [Simple X]
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    endScalar k (quantumTraceToDoubleDual ψ.hom) * endScalar k (quantumTraceToDoubleDual (ψ.invᘁ)) ≠ 0 := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have h1 : HasScalarEnd k (𝟙_ C) := isSplit_unit k
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX f =>
    (isSplit_of_simple k X).exists_smul f
  have hr := @rightTrace_id_ne_zero_of_simple k _ C _ _ _ _ _ _ hsplit X (Xᘁ : C) _ _
    (exactPairingCongrRight ψ)
  have hl := @leftTrace_id_ne_zero_of_simple k _ C _ _ _ _ _ _ hsplit X (Xᘁ : C) _ _
    (exactPairingCongrRight ψ)
  rw [quantumTrace_hom_eq_rightTrace, quantumTrace_mate_inv_eq_leftTrace]
  exact mul_ne_zero (fun h0 => hr ((h1.coeff_eq_zero_iff _).mp h0))
    fun h0 => hl ((h1.coeff_eq_zero_iff _).mp h0)

/-- In a fusion category over an algebraically closed field of characteristic zero, for any
isomorphisms `ψ a` of the representatives of the classes of simple objects with their double
duals, each scalar `d₊ d₋`, with `d₊` the quantum trace of `ψ a` and `d₋` that of the dual of
`(ψ a)⁻¹`, is a root of a monic integer polynomial whose complex roots are nonnegative real
numbers. -/
theorem exists_monic_aeval_endScalar_quantumTrace_mul_out [CharZero k] [Fintype (SimpleClass C)]
    (ψ : ∀ a : SimpleClass C, a.rep ≅ ((a.repᘁ : C)ᘁ : C)) (a : SimpleClass C) :
    ∃ P : Polynomial ℤ, P.Monic ∧
      Polynomial.aeval (endScalar k (quantumTraceToDoubleDual (ψ a).hom) *
        endScalar k (quantumTraceToDoubleDual ((ψ a).invᘁ))) P = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z P = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  classical
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 : HasScalarEnd k (𝟙_ C) := isSplit_unit k
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX f =>
    (isSplit_of_simple k X).exists_smul f
  have hX : SquaredNorm.IsFrame k (fun a : SimpleClass C => a.rep) := by
    refine ⟨fun a => isSplit_of_simple k a.rep, fun a b hab f => ?_⟩
    let _ := AdmitsLocallyFinite.toAbelian k C
    exact (SimpleClass.homOrthogonal_out.eq_zero hab f)
  have hY : ∀ a : SimpleClass C, HasScalarEnd k (a.repᘁ : C) := fun a =>
    have : Simple (a.repᘁ : C) := AdmitsMultitensor.simple_of_exactPairing k a.rep (a.repᘁ : C)
    isSplit_of_simple k (a.repᘁ : C)
  have hD : ∀ V : C, Nonempty (SquaredNorm.Decomp (fun a : SimpleClass C => a.rep) V) :=
    fun V => (nonempty_decomposition_out k V).elim fun D =>
      SquaredNorm.Decomp.nonempty_of_decomposition D
  have hr : ∀ a : SimpleClass C, @Pivotal.rightTrace C _ _ a.rep (a.repᘁ : C) _
      (exactPairingCongrRight (ψ a)) (𝟙 a.rep) ≠ 0 := fun a =>
    @rightTrace_id_ne_zero_of_simple k _ C _ _ _ _ _ _ hsplit a.rep (a.repᘁ : C) _ _
      (exactPairingCongrRight (ψ a))
  have hl : ∀ a : SimpleClass C, @Pivotal.leftTrace C _ _ a.rep (a.repᘁ : C) _
      (exactPairingCongrRight (ψ a)) (𝟙 a.rep) ≠ 0 := fun a =>
    @leftTrace_id_ne_zero_of_simple k _ C _ _ _ _ _ _ hsplit a.rep (a.repᘁ : C) _ _
      (exactPairingCongrRight (ψ a))
  have key := @SquaredNorm.exists_monic_aeval_rightTrace_mul_leftTrace k _ C _ _ _ _ _ _
    (SimpleClass C) _ _ _ _ (fun a => a.rep) (fun a => (a.repᘁ : C)) (fun a => inferInstance)
    (fun a => exactPairingCongrRight (ψ a)) hX hY h1 hr hl hD a
  rw [quantumTrace_hom_eq_rightTrace, quantumTrace_mate_inv_eq_leftTrace]
  exact key

/-- In a fusion category over an algebraically closed field of characteristic zero, for a
simple object `X` and an isomorphism `ψ : X ≅ Xᘁᘁ`, the scalar `d₊ d₋`, with `d₊` the quantum
trace of `ψ` and `d₋` that of the dual of `ψ⁻¹`, is a root of a monic integer polynomial whose
complex roots are nonnegative real numbers. -/
theorem exists_monic_aeval_endScalar_quantumTrace_mul [CharZero k] {X : C} [Simple X]
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    ∃ P : Polynomial ℤ, P.Monic ∧
      Polynomial.aeval (endScalar k (quantumTraceToDoubleDual ψ.hom) *
        endScalar k (quantumTraceToDoubleDual (ψ.invᘁ))) P = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z P = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨e⟩ := SimpleClass.rep_iso X
  have key := exists_monic_aeval_endScalar_quantumTrace_mul_out k
    (fun a : SimpleClass C => (nonempty_iso_rightDual_rightDual k a.rep).some) (SimpleClass.of X)
  rw [← endScalar_quantumTrace_mul_eq_of_iso k e _ ψ] at key
  exact key

/-- **Nonvanishing of the sum of squared norms.** In a fusion category over an algebraically
closed field of characteristic zero, for any isomorphisms `ψ a` of the representatives of the
classes of simple objects with their double duals, the sum over the classes of the scalars
`d₊ d₋`, with `d₊` the quantum trace of `ψ a` and `d₋` that of the dual of `(ψ a)⁻¹`, is not
zero. -/
theorem sum_endScalar_quantumTrace_mul_ne_zero [CharZero k] [Fintype (SimpleClass C)]
    (ψ : ∀ a : SimpleClass C, a.rep ≅ ((a.repᘁ : C)ᘁ : C)) :
    ∑ a : SimpleClass C, endScalar k (quantumTraceToDoubleDual (ψ a).hom) *
      endScalar k (quantumTraceToDoubleDual ((ψ a).invᘁ)) ≠ 0 := by
  have hunit : Simple (𝟙_ C) := AdmitsTensor.simple_unit k C
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.of (𝟙_ C)⟩
  exact SquaredNorm.sum_ne_zero_of_nonneg_roots _
    (fun a => endScalar_quantumTrace_mul_ne_zero k (ψ a))
    fun a => exists_monic_aeval_endScalar_quantumTrace_mul_out k ψ a

end Fusion

end CatLib.TensorCategory
