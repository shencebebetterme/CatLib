/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:26:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RootLocalization
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.Separable

/-! # Testing the derivative by differences of conjugates

A product over the other conjugates computes the derivative. A
multiplicatively closed condition on the differences is enough.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
variable {S F L : Type} [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [Field F] [Algebra S F] [IsFractionRing S F]
    [Field L] [IsAlgClosed L] [Algebra S L] [Algebra F L] [IsScalarTower S F L]
    [Algebra.IsAlgebraic F L]

theorem derivative_mem (U : Submonoid L) {b : L}
    (h : IsIntegral S b) (s : IsSeparable F b)
    (dif : ∀ σ : Gal(L/F), σ b ≠ b → b - σ b ∈ U) :
    aeval b (derivative (minpoly S b)) ∈ U := by
  classical
  let p := (minpoly F b).map (algebraMap F L)
  have mon : p.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral _)).map _
  have sep : p.Separable := Polynomial.Separable.map s
  have eq : p = (minpoly S b).map (algebraMap S L) := by
    unfold p
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' F h,Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq]
  have root (x : L) : x ∈ p.roots ↔ aeval x (minpoly F b) = 0 := by
    rw [Polynomial.mem_roots mon.ne_zero,Polynomial.IsRoot.def,eval_map_algebraMap]
  have ib := (root b).mpr (minpoly.aeval _ _)
  rw [← eval_map_algebraMap,← derivative_map,← eq,
    (IsAlgClosed.splits p).eval_root_derivative mon ib]
  apply U.multiset_prod_mem
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
  have nx : x ≠ b := by rintro rfl; exact (Polynomial.nodup_roots sep).notMem_erase hx
  have : Normal F L := { splits' := fun _ => IsAlgClosed.splits _ }
  obtain ⟨σ,e⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic b)
    ((root x).mp (Multiset.mem_of_mem_erase hx))
  rw [← e] at nx ⊢
  exact dif σ nx

end CatLib.Frobenius.External.Companion.Affine
