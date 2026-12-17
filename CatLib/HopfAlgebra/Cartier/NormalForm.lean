/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:16:36 +08:00
-/
module

public import CatLib.HopfAlgebra.Cartier.IdentityBlock
public import CatLib.HopfAlgebra.WeightIndependence
public import Mathlib.Algebra.SkewMonoidAlgebra.Lift
public import Mathlib.LinearAlgebra.DFinsupp

/-! # Normal form in EGNO 5.10.2

Each weight space consists of the products xg for a fixed grouplike g
and x in the enveloping algebra. The independence of these spaces
gives uniqueness of the coefficients, even over a nonclosed field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cartier

open WithConv Coalgebra Coradical finiteRational TensorProduct Primitive
attribute [local instance] Coradical.regularModule Coradical.regularTower
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
local notation "G" => GroupLike k H
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "U" => UniversalEnvelopingAlgebra k (Bialgebra.primitiveLieSubalgebra k H)
local notation "ιₚ" => Bialgebra.primitiveEnvelopingMap k H
local notation "D" => SkewMonoidAlgebra U G

open SkewMonoidAlgebra

theorem mem_block (g : G) (x : U) : ιₚ x * g.val ∈ weightSpace g := by
  have h : ιₚ x ∈ weightSpace (1 : G) := by
    rw [identityBlock]
    exact ⟨x, rfl⟩
  simpa only [one_mul] using translate h g

theorem exists_coefficient (g : G) {y : H} (hy : y ∈ weightSpace g) :
    ∃ x : U, ιₚ x * g.val = y := by
  rw [mem_weightSpace_iff, identityBlock] at hy
  obtain ⟨x, hx⟩ := hy
  change ιₚ x = y * (g⁻¹).val at hx
  exact ⟨x, by rw [hx, mul_assoc, ← GroupLike.val_mul, inv_mul_cancel, GroupLike.val_one,
    mul_one]⟩

omit [CharZero k] [IsCocomm k H] in
theorem normalForm_sum (F : D →ₗ[k] H)
    (hs : ∀ (g : G) (x : U), F (single g x) = ιₚ x * g.val)
    (z : D) : F z = ∑ g ∈ z.coeff.support, ιₚ (z.coeff g) * g.val := by
  calc
    _ = F (z.coeff.sum single) := congrArg F (sum_coeff_single z).symm
    _ = _ := by
      rw [Finsupp.sum, _root_.map_sum]
      exact Finset.sum_congr rfl fun g _ => hs g _

theorem normalForm_injective (F : D →ₗ[k] H)
    (hs : ∀ (g : G) (x : U), F (single g x) = ιₚ x * g.val)
    : Function.Injective F := by
  refine (injective_iff_map_eq_zero F).mpr ?_
  intro z hz
  rw [normalForm_sum F hs] at hz
  have he := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (iSupIndep_weightSpace k H)
    z.coeff.support (fun g => ιₚ (z.coeff g) * g.val) (fun g _ => mem_block g _) hz
  apply SkewMonoidAlgebra.ext
  intro g
  rw [coeff_zero, Finsupp.zero_apply]
  by_contra hne
  have h := he g (Finsupp.mem_support_iff.mpr hne)
  apply hne
  apply Bialgebra.primitiveEnvelopingMap_injective k H
  rw [map_zero]
  simpa only [mul_assoc, ← GroupLike.val_mul, mul_inv_cancel, GroupLike.val_one, mul_one,
    zero_mul] using congrArg (fun a => a * (g⁻¹).val) h

theorem normalForm_surjective (F : D →ₗ[k] H)
    (hs : ∀ (g : G) (x : U), F (single g x) = ιₚ x * g.val)
    (span : (⨆ g : G, weightSpace g) = ⊤) :
    Function.Surjective F := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← span]
  refine iSup_le fun g y hy => ?_
  obtain ⟨x, rfl⟩ := exists_coefficient g hy
  exact ⟨single g x, hs g x⟩

end CatLib.Cartier
