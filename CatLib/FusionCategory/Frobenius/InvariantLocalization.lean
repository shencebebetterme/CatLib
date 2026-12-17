/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:48:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InvariantFiniteness
public import CatLib.FusionCategory.Frobenius.LocalizedCokernel
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Nakayama

/-! # Closed points of the braid coinvariant algebra and localization

Finite generation in Proposition 2.3 makes the invariant algebra
Noetherian and Jacobson, with residue field ℂ at every closed point.
The fibers of the column modules are finite-dimensional. On the tensor
unit the quotient map is ordinary evaluation, and the unit projector
acts by the identity.

For the support argument in §3, surjectivity on the residue fibers over
an open set already gives surjectivity on the corresponding localizations
by Nakayama. A power of the defining ideal then kills the cokernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C] (X U : C)

local notation "R" => InvariantAlgebra X
local notation "M" => ColumnModule X U

theorem noetherian_invariants : IsNoetherianRing R := by
  let := finiteType_invariants_complex X
  exact Algebra.FiniteType.isNoetherianRing ℂ _

theorem jacobson_invariants : IsJacobsonRing R := by
  let := finiteType_invariants_complex X
  exact isJacobsonRing_of_finiteType (A := ℂ)

theorem scalarTower_columns : IsScalarTower ℂ R M := by
  apply IsScalarTower.of_algebraMap_smul
  intro c f
  induction f using DirectSum.induction_on with
  | zero => rw [smul_zero, smul_zero]
  | add _ _ h h' => rw [smul_add, h, h', smul_add]
  | of i f => rw [algebraMap_smul_of, DirectSum.of_smul ℂ]

variable (m : Ideal (InvariantAlgebra X)) [m.IsMaximal]

theorem finite_residue : Module.Finite ℂ (R ⧸ m) := by
  let := finiteType_invariants_complex X
  let := Ideal.Quotient.field m
  exact finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ m)

/-- The canonical scalar map at every closed point is invertible. -/
def residueEquiv : (R ⧸ m) ≃ₐ[ℂ] ℂ := by
  let := finite_residue X m
  exact (AlgEquiv.ofBijective (Algebra.ofId ℂ (R ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm

/-- Evaluation of invariants at the closed point `m`. -/
def evaluation : R →ₐ[ℂ] ℂ := (residueEquiv X m).toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m)

@[simp] theorem evaluation_eq_zero (r : R) : evaluation X m r = 0 ↔ r ∈ m := by
  change residueEquiv X m (Ideal.Quotient.mk m r) = 0 ↔ _
  rw [map_eq_zero_iff _ (residueEquiv X m).injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Multiplicity space after base change to the point `m`. -/
abbrev ColumnFiber := (R ⧸ m) ⊗[R] M

theorem finite_columnFiber : FiniteDimensional ℂ (ColumnFiber X U m) := by
  let := finite_residue X m
  let := finite_columns_complex X U
  let := Module.Finite.base_change R (R ⧸ m) M
  exact Module.Finite.trans (R ⧸ m) _

attribute [local instance] scalarTower_columns

/-- The same fiber as a quotient by the action of the maximal ideal. -/
def columnFiberEquivQuot :
    ColumnFiber X U m ≃ₗ[ℂ] M ⧸ (m • (⊤ : Submodule R M)).restrictScalars ℂ :=
  (TensorProduct.quotTensorEquivQuotSMul M m).restrictScalars ℂ

/-- Reduction of a column modulo the point. -/
def toColumnFiber : M →ₗ[R] ColumnFiber X U m := TensorProduct.mk R (R ⧸ m) M 1

omit [m.IsMaximal] in
theorem toColumnFiber_surjective : Function.Surjective (toColumnFiber X U m) :=
  TensorProduct.mk_surjective R M (R ⧸ m) Ideal.Quotient.mk_surjective

omit [m.IsMaximal] in
theorem toColumnFiber_ker : LinearMap.ker (toColumnFiber X U m) = m • ⊤ := by
  ext y
  rw [LinearMap.mem_ker]
  change 1 ⊗ₜ[R] y = (0 : ColumnFiber X U m) ↔ _
  rw [← (TensorProduct.quotTensorEquivQuotSMul M m).injective.eq_iff,
    LinearEquiv.map_zero, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
    Submodule.Quotient.mk_eq_zero]

theorem toColumnFiber_smul (r : R) (y : M) :
    toColumnFiber X U m (r • y) = evaluation X m r • toColumnFiber X U m y := by
  have he : algebraMap ℂ (R ⧸ m) (evaluation X m r) = Ideal.Quotient.mk m r :=
    (residueEquiv X m).symm_apply_apply (Ideal.Quotient.mk m r)
  change 1 ⊗ₜ[R] (r • y) = evaluation X m r • (1 ⊗ₜ[R] y)
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  apply congrArg (fun a : R ⧸ m => a ⊗ₜ[R] y)
  change Ideal.Quotient.mk m r * 1 = _
  rw [← he]
  exact (Algebra.smul_def (evaluation X m r) (1 : R ⧸ m)).symm

/-- The fiber over the tensor unit is canonically one-dimensional. -/
def unitFiberEquiv : ColumnFiber X (𝟙_ C) m ≃ₗ[ℂ] ℂ :=
  ((TensorProduct.rid R (R ⧸ m)).restrictScalars ℂ).trans (residueEquiv X m).toLinearEquiv

theorem unitFiberEquiv_tmul (r : R) :
    unitFiberEquiv X m (1 ⊗ₜ[R] r) = evaluation X m r := by
  change residueEquiv X m (TensorProduct.rid R (R ⧸ m) (1 ⊗ₜ[R] r)) = _
  rw [TensorProduct.rid_tmul]
  change residueEquiv X m (Ideal.Quotient.mk m r * 1) = _
  rw [mul_one]
  rfl

theorem unitFiber_finrank : Module.finrank ℂ (ColumnFiber X (𝟙_ C) m) = 1 := by
  rw [(unitFiberEquiv X m).finrank_eq, Module.finrank_self]

omit [m.IsMaximal] in
theorem unitProjection_fiber :
    LinearMap.baseChange (R ⧸ m) (unitProjection ℂ X (𝟙_ C)) = LinearMap.id := by
  rw [unitProjection_invariants]
  exact LinearMap.baseChange_id

/-- A localized map onto a column module admits one support exponent. -/
theorem exists_power_smul_mem_columns {L : Type*} [AddCommGroup L] [Module R L]
    (f : L →ₗ[R] M) (a : Ideal R)
    (hloc : ∀ (p : Ideal R) [p.IsMaximal], ¬ a ≤ p →
      Function.Surjective (LocalizedModule.map p.primeCompl f)) :
    ∃ h : ℕ, ∀ r ∈ a ^ h, ∀ y : M, r • y ∈ LinearMap.range f := by
  let := jacobson_invariants X
  let := noetherian_invariants X
  let := finite_columns_complex X U
  exact Hochschild.exists_power_smul_mem_range f a hloc

/-- The finite-target form of Nakayama used in §2.2. A surjection on the
residue fiber already gives surjectivity over the corresponding local ring. -/
theorem localized_surjective_of_fiber {A L N : Type*} [CommRing A]
    [AddCommGroup L] [Module A L] [AddCommGroup N] [Module A N] [Module.Finite A N]
    (f : L →ₗ[A] N) (p : Ideal A) [p.IsMaximal]
    (hs : Function.Surjective (LinearMap.baseChange (A ⧸ p) f)) :
    Function.Surjective (LocalizedModule.map p.primeCompl f) := by
  have h : (⊤ : Submodule A N) ≤ LinearMap.range f ⊔ p • ⊤ := by
    intro y _
    obtain ⟨z, hz⟩ := hs (1 ⊗ₜ[A] y)
    obtain ⟨x,rfl⟩ := TensorProduct.mk_surjective A L (A ⧸ p) Ideal.Quotient.mk_surjective z
    change LinearMap.baseChange (A ⧸ p) f (1 ⊗ₜ[A] x) = _ at hz
    rw [LinearMap.baseChange_tmul] at hz
    have he := congrArg (TensorProduct.quotTensorEquivQuotSMul N p) hz.symm
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul] at he
    exact Submodule.mem_sup.mpr ⟨f x, ⟨x,rfl⟩, y - f x,
      (Submodule.Quotient.eq _).mp he, add_sub_cancel _ _⟩
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_top h
  have nr : r ∉ p := fun hrp => p.one_notMem (by simpa using p.sub_mem hrp hr)
  have he := Submodule.localized₀_le_localized₀_of_smul_le p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl N) ⟨r,nr⟩ hr'
  rw [Submodule.localized₀_top, ← LinearMap.range_localizedMap_eq_localized₀_range
    _ (LocalizedModule.mkLinearMap p.primeCompl L)] at he
  exact LinearMap.range_eq_top.mp (top_unique he)

/-- Closed-point surjectivity suffices for the uniform support exponent. -/
theorem exists_power_smul_mem_columns_of_fiber {L : Type*} [AddCommGroup L] [Module R L]
    (f : L →ₗ[R] M) (a : Ideal R)
    (hfib : ∀ (p : Ideal R) [p.IsMaximal], ¬ a ≤ p →
      Function.Surjective (LinearMap.baseChange (R ⧸ p) f)) :
    ∃ h : ℕ, ∀ r ∈ a ^ h, ∀ y : M, r • y ∈ LinearMap.range f := by
  let := finite_columns_complex X U
  apply exists_power_smul_mem_columns X U f a
  intro p hp h
  exact localized_surjective_of_fiber f p (hfib p h)

/-- The same support argument for a subquotient of a column module,
as occurs when passing from chains to homology. -/
theorem exists_power_smul_mem_subquotient {L : Type*} [AddCommGroup L] [Module R L]
    (Z : Submodule R M) (B : Submodule R Z)
    (f : L →ₗ[R] (Z ⧸ B)) (a : Ideal R)
    (hloc : ∀ (p : Ideal R) [p.IsMaximal], ¬ a ≤ p →
      Function.Surjective (LocalizedModule.map p.primeCompl f)) :
    ∃ h : ℕ, ∀ r ∈ a ^ h, ∀ y : Z ⧸ B, r • y ∈ LinearMap.range f := by
  let := jacobson_invariants X
  let := noetherian_invariants X
  let := finite_columns_complex X U
  exact Hochschild.exists_power_smul_mem_range f a hloc

end CatLib.Frobenius.BraidCoinvariants
