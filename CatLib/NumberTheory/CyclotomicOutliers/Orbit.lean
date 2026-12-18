/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:07:46 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicHouse
public import Mathlib.NumberTheory.MahlerMeasure

/-! # Conjugate sets and the bounded-degree obstruction -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

/-- The distinct rational conjugates of an algebraic integer. -/
def orbit (x : ℂ) : Finset ℂ := ((minpoly ℤ x).map (algebraMap ℤ ℂ)).roots.toFinset

variable {x y : ℂ}

theorem mem_orbit (hx : IsIntegral ℤ x) : y ∈ orbit x ↔ ∃ σ : Aut, σ x = y := by
  rw [orbit,Multiset.mem_toFinset,mem_roots ((minpoly.monic hx).map _).ne_zero,
    IsRoot.def,eval_map,← aeval_def]
  refine ⟨exists_complex_lift_of_minpoly_root hx,?_⟩
  rintro ⟨σ,rfl⟩
  change aeval ((σ.toAlgHom.restrictScalars ℤ) x) _ = 0
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

theorem orbit_degree (hx : IsIntegral ℤ x) :
    (orbit x).card = (minpoly ℤ x).natDegree := by
  let p := (minpoly ℤ x).map (algebraMap ℤ ℂ)
  have eq : p = (minpoly ℚ x).map (algebraMap ℚ ℂ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx,Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
  have nd : p.roots.Nodup := by
    rw [eq]
    exact nodup_roots (minpoly.irreducible (hx.tower_top (A := ℚ))).separable.map
  exact (Multiset.toFinset_card_of_nodup nd).trans
    ((IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans ((minpoly.monic hx).natDegree_map _))

theorem orbit_sum (hx : IsIntegral ℤ x) (σ : Aut) (f : ℂ → ℝ) :
    ∑ z ∈ orbit x, f (σ z) = ∑ z ∈ orbit x, f z := by
  have perm (τ : Aut) (z : ℂ) (hz : z ∈ orbit x) : τ z ∈ orbit x := by
    obtain ⟨γ,rfl⟩ := (mem_orbit hx).mp hz
    exact (mem_orbit hx).mpr ⟨γ.trans τ,rfl⟩
  exact sum_bij' (fun z _ => σ z) (fun z _ => σ.symm z)
    (perm σ) (perm σ.symm) (fun z _ => σ.symm_apply_apply z)
    (fun z _ => σ.apply_symm_apply z) (fun _ _ => rfl)

/-- Northcott finiteness with an orbit-size bound and a house bound. -/
theorem finite_house_degree (k : ℕ) (B : ℝ) :
    {x : ℂ | IsIntegral ℤ x ∧ (orbit x).card ≤ k ∧ ∀ σ : Aut, ‖σ x‖ ≤ B}.Finite := by
  let b := max 1 B
  have hb : 1 ≤ b := le_max_left _ _
  have pos : 0 ≤ b := by linarith
  let S := {p : ℤ[X] | p.natDegree ≤ k ∧ (p.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ b ^ k}
  have fs : S.Finite := finite_mahlerMeasure_le k ⟨b ^ k,by positivity⟩
  apply (fs.biUnion (fun p _ => ((p.map (algebraMap ℤ ℂ)).roots.toFinset).finite_toSet)).subset
  rintro x ⟨hx,d,bound⟩
  refine Set.mem_biUnion (show minpoly ℤ x ∈ S from ?_) ?_
  · rw [orbit_degree hx] at d
    refine ⟨d,?_⟩
    let p := (minpoly ℤ x).map (algebraMap ℤ ℂ)
    have nd : p.roots.Nodup := by
      apply Multiset.toFinset_card_eq_card_iff_nodup.mp
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots,show p.natDegree = _ from
        (minpoly.monic hx).natDegree_map (algebraMap ℤ ℂ)]
      exact orbit_degree hx
    change p.mahlerMeasure ≤ _
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      show p.leadingCoeff = 1 from ((minpoly.monic hx).map _),norm_one,one_mul]
    let t : Finset ℂ := ⟨p.roots,nd⟩
    change ∏ y ∈ t, max 1 ‖y‖ ≤ b ^ k
    refine (Finset.prod_le_prod₀ (fun _ _ => le_max_of_le_left zero_le_one)
      (fun y hy => show max 1 ‖y‖ ≤ b from ?_)).trans ?_
    · obtain ⟨σ,rfl⟩ := (mem_orbit hx).mp (Multiset.mem_toFinset.mpr hy)
      exact max_le hb ((bound σ).trans (le_max_right _ _))
    rw [prod_const]
    apply pow_le_pow_right₀ hb
    change p.roots.card ≤ _
    rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    exact ((minpoly.monic hx).natDegree_map _).le.trans d
  · exact (mem_orbit hx).mpr ⟨AlgEquiv.refl,rfl⟩

end CatLib.CyclotomicMean
