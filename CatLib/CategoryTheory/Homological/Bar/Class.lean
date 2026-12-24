/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:25:47 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Resolution
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Representatives in the cohomology of a complex of modules

A concrete quotient map to the homology object of Mathlib's
`CochainComplex.of`.
-/

@[expose] public section
noncomputable section
namespace CatLib.CochainOf
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v
variable {k : Type*} [CommRing k] {M : ℕ → ModuleCat.{v} k}
  (d : ∀ n, M n ⟶ M (n+1)) (sq : ∀ n, d n ≫ d (n+1) = 0) (n : ℕ)

local notation "K" => CochainComplex.of M d sq

/-- Concrete cocycles for a differential supplied to `CochainComplex.of`. -/
abbrev cycles := LinearMap.ker (d n).hom

theorem d_eq : (K).d n (n+1) = d n := by
  simp only [CochainComplex.of, CochainComplex.of_d]

def cyclesIso : ModuleCat.of k (cycles d n) ≅ (K).cycles n where
  hom := (K).liftCycles (i := n) (ModuleCat.ofHom (cycles d n).subtype) (n+1)
    (by simp) (by
      rw [d_eq]
      ext x : 2
      exact x.property)
  inv := ModuleCat.ofHom (((K).iCycles n).hom.codRestrict (cycles d n) (fun x => by
    have h := (K).iCycles_d n (n+1)
    rw [d_eq] at h
    exact CategoryTheory.congr_fun h x))
  hom_inv_id := by
    apply (cancel_mono (ModuleCat.ofHom (cycles d n).subtype)).mp
    rw [assoc, id_comp]
    change _ ≫ (K).iCycles n = _
    rw [HomologicalComplex.liftCycles_i]
  inv_hom_id := by
    apply (cancel_mono ((K).iCycles n)).mp
    rw [assoc, HomologicalComplex.liftCycles_i, id_comp]
    rfl

@[reassoc (attr := simp)]
theorem cyclesIso_hom_i :
    (cyclesIso d sq n).hom ≫ (K).iCycles n = ModuleCat.ofHom (cycles d n).subtype :=
  by simp only [cyclesIso, HomologicalComplex.liftCycles_i]

/-- Map a concrete cycle to its class in the homology object. -/
def classOf : cycles d n →ₗ[k] (K).homology n :=
  ((cyclesIso d sq n).hom ≫ (K).homologyπ n).hom

theorem classOf_surjective : Function.Surjective (classOf d sq n) :=
  (ModuleCat.epi_iff_surjective ((cyclesIso d sq n).hom ≫ (K).homologyπ n)).mp inferInstance

theorem classOf_ι (x : cycles d n) :
    (K).homologyι n (classOf d sq n x) = (K).pOpcycles n x.val := by
  have h : (cyclesIso d sq n).hom ≫ (K).homologyπ n ≫ (K).homologyι n =
      ModuleCat.ofHom (cycles d n).subtype ≫ (K).pOpcycles n := by
    rw [HomologicalComplex.homology_π_ι, cyclesIso_hom_i_assoc]
  exact CategoryTheory.congr_fun h x

theorem classOf_eq_zero (x : cycles d n) :
    classOf d sq n x = 0 ↔ x.val ∈ ((K).sc n).f.hom.range := by
  rw [← ShortComplex.moduleCat_pOpcycles_eq_zero_iff]
  change _ ↔ (K).pOpcycles n x.val = 0
  rw [← classOf_ι]
  exact (map_eq_zero_iff ((K).homologyι n).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)).symm

theorem zero_classOf_eq_zero (x : cycles d 0) :
    classOf d sq 0 x = 0 ↔ x.val = 0 := by
  rw [classOf_eq_zero]
  change x.val ∈ ((K).d ((ComplexShape.up ℕ).prev 0) 0).hom.range ↔ _
  rw [(K).shape _ 0 (Nat.succ_ne_zero _)]
  simp

theorem succ_classOf_eq_zero (x : cycles d (n+1)) :
    classOf d sq (n+1) x = 0 ↔ ∃ b, d n b = x.val := by
  rw [classOf_eq_zero]
  change x.val ∈ ((K).d ((ComplexShape.up ℕ).prev (n+1)) (n+1)).hom.range ↔ _
  rw [CochainComplex.prev_nat_succ, d_eq]
  rfl

end CatLib.CochainOf
