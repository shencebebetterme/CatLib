/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:05:12 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Kernel
public import Mathlib.GroupTheory.Nilpotent

/-! # The kernel of the nth adjoint category of Rep(G) is the nth center -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory Category Limits
open scoped Classical FiniteGroupRepresentations
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G]
local notation "D" => FDRep k G

variable [Finite G] [IsAlgClosed k] [NeZero (Nat.card G : k)]
local notation "F" => Action.forget (FGModuleCat k) G

open Subgroup
open scoped commutatorElement
attribute [local instance] Abelian.hasFiniteBiproducts

theorem trivial_iff_fixed (X : D) : IsSumOfTensorUnits X ↔ ∀ g : G, fixedBy g X := by
  constructor
  · intro h g
    rw [← tensorSerreClosure_unit (k := k)] at h
    have t := fixedBy_isTensor (k := k) g
    exact h _ t (t.serre k) (fun Y e => e.symm ▸ t.unit)
  · intro h
    apply (simpleSupport_unit_iff k X).mp
    rintro i ⟨f,nz⟩
    have ex : ∃ a : 𝟙_ (FGModuleCat k) ⟶ i.rep.V, a ≠ 0 := by
      by_contra! miss
      apply id_nonzero i.rep
      apply (F).map_injective
      rw [Functor.map_zero,(F).map_id]
      apply unit_ext
      intro a
      rw [miss a,zero_comp,zero_comp]
    obtain ⟨a,ha⟩ := ex
    let b : 𝟙_ D ⟶ i.rep := ⟨a,fun g => by
      change 𝟙 _ ≫ a = a ≫ operator i.rep g
      rw [fixedBy.of_simple f nz (h g),id_comp,comp_id]⟩
    have n : b ≠ 0 := fun t => ha (congrArg Action.Hom.hom t)
    let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
    let := isIso_of_hom_simple n
    have e := SimpleClass.of_eq_iff.mpr ⟨(asIso b).symm ≪≫ (fusionUnitClassRepIso k).symm⟩
    simpa only [SimpleClass.of_rep,Set.mem_singleton_iff] using e

variable (k) in
theorem fixedBy_upper (n : ℕ) (g : G) :
    (∀ X : D, tensorUpperCentral n X → fixedBy g X) ↔ g ∈ upperCentralSeries G n := by
  induction n generalizing g with
  | zero =>
    rw [upperCentralSeries_zero,mem_bot]
    refine ⟨fun h => ?_,fun e X _ => e.symm ▸ op_one X⟩
    let b := Pi.basisFun k G
    have t := h (functions k G) trivial
    have eq := LinearMap.congr_fun (congrArg (fun a => a.hom.hom) t) (b 1)
    change TannakaDuality.FiniteGroup.leftRegular g (b 1) = b 1 at eq
    rw [leftRegular_basis k G,mul_one] at eq
    exact b.injective eq
  | succ n ih =>
    rw [tensorUpperCentral,fixedBy_adjoint,mem_upperCentralSeries_succ_iff]
    constructor
    · intro h y
      apply (ih _).mp
      intro X hx
      apply fixedBy.of_constituents
      intro i f nz
      apply h i.rep _ y
      cases n with
      | zero => trivial
      | succ m =>
        let := mono_of_nonzero_from_simple nz
        exact (show IsTensorSubcategory (tensorUpperCentral (C := D) (m+1)) from
          tensorSerreClosure_isTensor _).of_mono f hx
    · intro h X _ hx y
      exact (ih _).mpr (h y) X hx

variable (k G) in
/-- Nilpotence holds in exactly the same number of steps for G and Rep(G). -/
theorem upper_eq_units_iff (n : ℕ) :
    (∀ X : D, tensorUpperCentral n X ↔ IsSumOfTensorUnits X) ↔
      upperCentralSeries G n = ⊤ := by
  constructor
  · intro h
    exact top_unique fun g _ => (fixedBy_upper k n g).mp fun X hx =>
      (trivial_iff_fixed X).mp ((h X).mp hx) g
  · intro h X
    refine ⟨fun hx => (trivial_iff_fixed X).mpr fun g => ?_, units_le_upperCentral n X⟩
    exact (fixedBy_upper k n g).mpr (by rw [h]; trivial) X hx

variable (k G) in
theorem nilpotent_iff : IsNilpotentFusion D ↔ Group.IsNilpotent G := by
  exact ⟨fun ⟨n,h⟩ => ⟨n,(upper_eq_units_iff k G n).mp h⟩,
    fun ⟨n,h⟩ => ⟨n,(upper_eq_units_iff k G n).mpr h⟩⟩

end CatLib.FiniteGroupRepresentations
