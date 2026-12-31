/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:07:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidueCharts
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Normality and the function fields of standard charts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open IntermediateField

variable {k K J : Type} [Field k] [Field K] [Algebra k K] {x : J → K} {D : Subring K}
    {b : MvPolynomial J k} {F : IntermediateField k K}

/-- A normal affine chart inside its function field. -/
structure Normal (D : Subring K) (F : IntermediateField k K) : Prop where
  noetherian : IsNoetherianRing D
  normal : IsIntegrallyClosed D
  le : D ≤ F.toSubring
  fractions : ∀ z ∈ F, ∃ u ∈ D, ∃ v ∈ D, z = u / v

namespace Normal

variable (h : Normal D F)

def embed : D →+* F := Subring.inclusion h.le

include h

theorem fractionRing :
    let _ := h.embed.toAlgebra
    IsFractionRing D F := by
  let _ := h.embed.toAlgebra
  have : FaithfulSMul D F :=
    (faithfulSMul_iff_algebraMap_injective D F).mpr (Subring.inclusion_injective h.le)
  refine IsFractionRing.of_field D F fun z => ?_
  obtain ⟨u,hu,v,hv,eq⟩ := h.fractions z z.2
  exact ⟨⟨u,hu⟩,⟨v,hv⟩,Subtype.ext eq⟩

theorem descends {z : K} (hz : z ∈ F) (int : IsIntegral D z) : z ∈ D := by
  let _ := h.embed.toAlgebra
  have := h.fractionRing
  have := h.normal
  have : IsScalarTower D F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have u : IsIntegral D (⟨z,hz⟩ : F) :=
    IsIntegral.tower_bot (algebraMap F K).injective int
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral u
  exact (show a.val = z from congrArg Subtype.val ha) ▸ a.2

end Normal

theorem poly_eq (k : Type) [Field k] [Algebra k K] (x : J → K) :
    poly (algebraMap k K) x = (Algebra.adjoin k (range x)).toSubring := by
  apply le_antisymm
  · exact poly_le (Algebra.adjoin k _).algebraMap_mem
      (fun j => Algebra.subset_adjoin (mem_range_self _))
  intro z hz
  change z ∈ Algebra.adjoin k _ at hz
  induction hz using Algebra.adjoin_induction with
  | mem z h => obtain ⟨j,rfl⟩ := h; exact poly_coord _ _ j
  | algebraMap c => exact poly_scalar _ _ c
  | add _ _ _ _ m n => exact Subring.add_mem _ m n
  | mul _ _ _ _ m n => exact Subring.mul_mem _ m n

attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

theorem Parameters.normal [Finite J] (h : Parameters (algebraMap k K) x D b) :
    Normal D (adjoin k (range x)) := by
  let _ := h.map.toAlgebra
  have := h.localization
  have le : poly (algebraMap k K) x ≤ (adjoin k (range x)).toSubring :=
    poly_le (adjoin k _).algebraMap_mem (fun _ => subset_adjoin _ _ (mem_range_self _))
  obtain ⟨u,_,hu⟩ := h.unit
  refine ⟨IsLocalization.isNoetherianRing (Submonoid.powers b) D inferInstance,
    isIntegrallyClosed_of_isLocalization D _
      (powers_le_nonZeroDivisors_of_noZeroDivisors h.nz),
    hu.contains le ?_,fun z hz => ?_⟩
  · rw [Units.val_inv_eq_inv_val]
    exact (adjoin k _).inv_mem (le hu.mem)
  obtain ⟨a,m,b,n,rfl⟩ := mem_adjoin_iff_div.mp hz
  have sub := h.le
  rw [poly_eq] at sub
  exact ⟨a,sub m,b,sub n,rfl⟩

variable {E : Type} [Fintype E] {a y : E → Kˣ} {i : Choice E} {n m : ℕ}
    (f : Flag k (values a) i n)
    [Algebra.IsAlgebraic (adjoin k (range (values a))) K]
    (one : ∃ d, a d = 1) {v : Fin n → K} (ind : AlgebraicIndependent k v)

include f one ind in
theorem Flag.ordinary_normal : Normal (affine k (values (weight a)) i).toSubring
    (adjoin k (range (values a))) := by
  obtain ⟨_,h⟩ := f.ordinary_parameters one ind
  rw [← f.exact_field one]
  exact h.normal

include one ind in
theorem Flag.root_normal (root : ∀ d, y d ^ m = a d) :
    Normal (f.rooted y) (adjoin k (range (values (f.coord y)))) := by
  obtain ⟨_,h⟩ := f.root_parameters one ind root
  exact h.normal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
