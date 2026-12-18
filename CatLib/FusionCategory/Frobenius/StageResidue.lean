/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:34:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitMatching
public import CatLib.NumberTheory.FiniteProductSpan
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.Basic

/-! # The field of residue character values on a stage

Closure of the acting fusion rules makes the prime-field span of the
values a field. Its degree gives a common Frobenius period.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.PrimeOrbit
open CategoryTheory MonoidalCategory FusionCenter Finset Module IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "T" n => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ) ((n)+1)
local notation "N" => fusionMultiplicity ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {K : Type} [Field K]
variable [Fact l.Prime] [Algebra (ZMod l) K]

def actorField (l : ℕ) [Fact l.Prime] [Algebra (ZMod l) K] (χ : I → K) (n : ℕ) :
    IntermediateField (ZMod l) K :=
  adjoin (ZMod l) (Set.range fun a : T n => χ a.val)

theorem actor_span (l : ℕ) [Fact l.Prime] [Algebra (ZMod l) K]
    {χ : I → K} (h : ResidueCharacter V χ) (n : ℕ) :
    (actorField l χ n).toSubalgebra.toSubmodule =
      Submodule.span (ZMod l) (Set.range fun a : T n => χ a.val) := by
  refine adjoin_eq_span_of_products _ _ ?_ ?_
  · have mem : fusionUnitClass ℂ ∈ T n := (closed_stage (B) _).unit
      (by rw [← show (B).basis (fusionUnitClass ℂ) = 1 from fusionClassBasis_unit ℂ]; simp)
    exact Submodule.subset_span ⟨⟨_,mem⟩,h.unit⟩
  intro a b
  rw [h.mul a.val b.val]
  apply Submodule.sum_mem
  intro j _
  by_cases e : N a.val.rep b.val.rep j.rep = 0
  · simp [e]
  have occ : (B).Occurs a.val b.val j := (Perron.occurs ..).mpr
    (by unfold Perron.N; exact Nat.cast_ne_zero.mpr e)
  have mem : j ∈ T n := (closed_stage (B) _).mul a.property b.property occ
  rw [← map_natCast (algebraMap (ZMod l) K),← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,mem⟩,rfl⟩)

theorem actor_period [Finite K] {χ : I → K} {n : ℕ} {a : I} (ha : a ∈ T n) :
    χ a ^ (l ^ finrank (ZMod l) (actorField l χ n)) = χ a := by
  let E := actorField l χ n
  let x : E := ⟨χ a,subset_adjoin _ _ ⟨⟨a,ha⟩,rfl⟩⟩
  let := Fintype.ofFinite E
  have eq := FiniteField.pow_card x
  rw [Module.card_eq_pow_finrank (K := ZMod l),ZMod.card] at eq
  exact congrArg (fun t : E => (t : K)) eq

end CatLib.Frobenius.Tower.PrimeOrbit
