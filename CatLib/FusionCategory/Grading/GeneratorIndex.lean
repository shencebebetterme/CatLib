/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:55:42 +08:00
-/
module

public import CatLib.FusionCategory.Grading.BrauerCriterion
public import CatLib.FusionCategory.Grading.TensorOrder
public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.FusionRing.Grading.ImprimitivityIndex
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # The index of a faithful simple object

Burciu, arXiv:1503.04601, Theorems 4.1 and 4.2 and Corollary 4.4.
The index is defined spectrally. The universal group is identified with
a cyclic group by an isomorphism carrying the generator to the degree
of the given object.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) k
local notation "U" => fusionUniversalGradingGroup k C
local notation "γ" => fusionUniversalGrading k C

/-- Burciu's index counts distinct eigenvalues of left multiplication
on the spectral circle of radius FPdim(X). -/
def tensorIndex (X : C) : ℕ := (B).imprimitivityIndex (fusionObjectClass k X)

theorem fusionObjectClass_nonneg (X : C) (i : SimpleClass C) :
    0 ≤ (B).basis.repr (fusionObjectClass k X) i := by
  rw [fusionObjectClass_coord]
  exact Int.natCast_nonneg _

/-- Generating as a tensor subcategory and reaching every simple by
ordinary nonnegative powers are equivalent, even for a reducible object. -/
theorem isTensorGenerator_iff_powerGenerates (X : C) :
    IsTensorGenerator X ↔ (B).PowerGenerates (fusionObjectClass k X) := by
  let x := fusionObjectClass k X
  let P := tensorSerreClosure (fun Y => Y = X)
  have t : IsTensorSubcategory P := tensorSerreClosure_isTensor _
  constructor
  · intro h
    let S := ClosedSimpleClasses.ofTensorClosed k
      (fun i => ∃ n : ℕ, (B).basis.repr (x ^ n) i ≠ 0)
      (by
        refine ⟨0, ?_⟩
        rw [pow_zero, ← show (B).basis (fusionUnitClass k) = 1 from fusionClassBasis_unit k]
        simp)
      (by
        rintro i j l ⟨m, hm⟩ ⟨n, hn⟩ hc
        refine ⟨m+n, (B).occurs_pow_add (fusionObjectClass_nonneg k X) hm hn ?_⟩
        change (fusionClassBasis k).repr (fusionClassBasis k i * fusionClassBasis k j) l ≠ 0
        rw [fusionClassBasis_mul_coeff]
        exact Int.natCast_ne_zero.mpr hc)
    have sx : S.property X := by
      intro i hi
      refine ⟨1, ?_⟩
      rw [pow_one]
      unfold x
      rw [fusionObjectClass_coord]
      exact Int.natCast_ne_zero.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr hi).ne'
    intro i
    have hi : P i.rep := by rw [show P = ⊤ from h]; trivial
    exact (S.simple_rep i).mp (hi _ S.isTensor (S.isTensor.serre k) (fun Y e => e.symm ▸ sx))
  · intro h
    have pow (n : ℕ) : P (tensorPowerObject X n) := by
      induction n with
      | zero => exact t.unit
      | succ n ih => exact t.tensor (fun _ _ _ gen => gen _ rfl) ih
    apply top_unique
    intro Y _
    apply (t.iff_support k Y).mpr
    intro i _
    obtain ⟨n, hn⟩ := h i
    obtain ⟨f, hf⟩ := (tensorPower_coeff_iff k X i n).mp hn
    let := mono_of_nonzero_from_simple hf
    exact t.of_mono f (pow n)

/-- Burciu 3.14. Generation forces trivial character kernel, even
without a commutativity assumption. -/
theorem IsTensorGenerator.trivialKernel {X : C} (h : IsTensorGenerator X) :
    HasTrivialCharacterKernel k X := by
  intro χ val
  have gen := (isTensorGenerator_iff_powerGenerates k X).mp h
  have nz : χ.toIntLinearMap ≠ 0 := by
    intro z
    exact one_ne_zero ((map_one χ).symm.trans (DFunLike.congr_fun z 1))
  obtain ⟨_, eq⟩ := (B).eigenfunctional_on_power (fusionBasedRingData_isFusion k).2
    (fusionObjectClass_nonneg k X) gen (norm_one (α := ℂ)) χ.toIntLinearMap nz
    (by intro y; change χ (_ * _) = _; rw [map_mul, val, one_mul]; rfl)
  have e : χ.toIntLinearMap = Complex.ofRealHom.toIntLinearMap.comp (B).fpDim := by
    apply (B).basis.ext
    intro i
    obtain ⟨n, hn⟩ := gen i
    rw [eq i n hn, one_pow, one_mul, show χ.toIntLinearMap 1 = 1 from map_one χ, one_mul]
    rfl
  exact fun y => DFunLike.congr_fun e y

theorem trivialKernel_iff_tensorGenerator
    (comm : ∀ i j : SimpleClass C, fusionClassBasis k i * fusionClassBasis k j =
      fusionClassBasis k j * fusionClassBasis k i) (X : C) :
    HasTrivialCharacterKernel k X ↔ IsTensorGenerator X :=
  ⟨fun h => h.tensorGenerator k comm, fun h => h.trivialKernel k⟩

namespace IsTensorGenerator
variable {X : C} [Simple X] (h : IsTensorGenerator X)
include h

/-- The spectral index of a faithful simple equals the order of its degree. -/
theorem index_eq_orderOf :
    tensorIndex k X = orderOf ((γ).degree (SimpleClass.of X)) := by
  have gen := (isTensorGenerator_iff_powerGenerates k X).mp h
  have eq : fusionObjectClass k X = (B).basis (SimpleClass.of X) := by
    rw [← fusionObjectClass_iso k (SimpleClass.repOfIso X), fusionObjectClass_rep]
    rfl
  unfold tensorIndex
  rw [eq] at gen ⊢
  exact (B).imprimitivityIndex_eq_orderOf (fusionBasedRingData_isFusion k).2 _ gen

/-- Theorem 4.1 for a faithful simple, with no order imposed on m and n. -/
theorem power_modEq {Y : C} [Simple Y] {m n : ℕ}
    {f : Y ⟶ tensorPowerObject X m} {g : Y ⟶ tensorPowerObject X n}
    (hf : f ≠ 0) (hg : g ≠ 0) : m ≡ n [MOD tensorIndex k X] := by
  have hx := ((γ).component k C _).prop_of_iso (SimpleClass.repOfIso X)
    (((γ).component_simple_rep _ _).mpr rfl)
  have deg (r : ℕ) {a : Y ⟶ tensorPowerObject X r} (ha : a ≠ 0) :
      (γ).degree (SimpleClass.of Y) = (γ).degree (SimpleClass.of X) ^ r :=
    (γ).tensorPower_support hx r _ ⟨(SimpleClass.repOfIso Y).hom ≫ a,
      fun e => ha (by simpa using congrArg ((SimpleClass.repOfIso Y).inv ≫ ·) e)⟩
  rw [h.index_eq_orderOf k]
  exact pow_eq_pow_iff_modEq.mp ((deg m hf).symm.trans (deg n hg))

/-- Burciu's numerical equality for the universal group. -/
theorem index_eq_universalCard : tensorIndex k X = Nat.card U :=
  (h.index_eq_orderOf k).trans (orderOf_eq_card_of_zpowers_eq_top (h.zpowers_degree k))

/-- Theorem 4.2, with the generator specified. -/
def indexEquiv (h : IsTensorGenerator X) : Multiplicative (ZMod (tensorIndex k X)) ≃* U :=
  zmodMulEquivOfGenerator (g := (γ).degree (SimpleClass.of X))
    (fun x => by rw [h.zpowers_degree k]; trivial) (h.index_eq_universalCard k).symm

theorem indexEquiv_one :
    h.indexEquiv k (Multiplicative.ofAdd 1) = (γ).degree (SimpleClass.of X) := by
  simp [indexEquiv]

/-- Corollary 4.4. The index divides the least positive tensor return. -/
theorem index_dvd_order : tensorIndex k X ∣ simpleTensorOrder k X := by
  rw [h.index_eq_universalCard k]
  exact h.universalCard_dvd k

end IsTensorGenerator
end CatLib
