/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:33:01 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicOutliers.Orbit
public import CatLib.NumberTheory.SmallHouse.Trace

/-! # Finiteness for bounded norms in a fixed cyclotomic order
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open scoped ComplexConjugate
open Finset

variable {n : ℕ} {x : ℂ}

/-- The cyclotomic order is generated over the integers by one primitive root. -/
theorem ring_eq_adjoin [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    R n = Algebra.adjoin ℤ {ζ} := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    intro z hz
    obtain ⟨k,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact pow_mem (Algebra.subset_adjoin (Set.mem_singleton ζ)) k
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (root_mem hζ.pow_eq_one))

theorem ring_fg (hn : 0 < n) : (R n).toSubmodule.FG := by
  let : NeZero n := ⟨hn.ne'⟩
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  rw [ring_eq_adjoin hζ]
  exact (hζ.isIntegral hn).fg_adjoin_singleton

/-- Every conjugate of an element occurs among evaluations in a Galois sample. -/
theorem Sample.orbit_card_le (A : Sample n) (hx : x ∈ R n) :
    (orbit x).card ≤ A.size := by
  let i : Fin A.size := ⟨0,A.nonempty⟩
  rw [← Fintype.card_fin A.size]
  classical
  refine le_trans (Finset.card_le_card (t := univ.image (fun j => A.g j x)) ?_)
    (Finset.card_image_le.trans_eq Finset.card_univ)
  intro y hy
  obtain ⟨σ,rfl⟩ := (mem_orbit (integral A.pos hx)).mp hy
  obtain ⟨π,h⟩ := A.perm (σ.trans (A.g i).symm)
  refine mem_image.mpr ⟨π i,mem_univ _,?_⟩
  rw [h i x hx]
  simp

/-- In one cyclotomic order, bounded Galois conjugates give a finite set. -/
theorem finite_of_conjugates_le (hn : 0 < n) (b : ℝ) :
    {x : ℂ | x ∈ R n ∧ ∀ σ : Aut, ‖σ x‖ ≤ b}.Finite := by
  obtain ⟨A⟩ := sample hn
  exact (finite_house_degree A.size b).subset fun _ hx =>
    ⟨integral hn hx.1,A.orbit_card_le hx.1,hx.2⟩

/-- Integer squared norms are constant across the embeddings. -/
theorem norm_sq_eq_int (hn : 0 < n) (hx : x ∈ R n)
    {m : ℤ} (he : ‖x‖ ^ 2 = m) (σ : Aut) : ‖σ x‖ ^ 2 = m := by
  rw [norm_sq_map hn hx σ, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
  simp

/-- For integral squared norms a bound at the chosen embedding suffices. -/
theorem finite_of_norm_sq_le (hn : 0 < n) (b : ℝ) :
    {x : ℂ | x ∈ R n ∧ ∃ m : ℤ, ‖x‖ ^ 2 = m ∧ (m : ℝ) ≤ b}.Finite := by
  refine (finite_of_conjugates_le hn (Real.sqrt b)).subset ?_
  rintro x ⟨hx,m,he,hm⟩
  refine ⟨hx, fun σ => Real.le_sqrt_of_sq_le ?_⟩
  rwa [norm_sq_eq_int hn hx he]

end CatLib.CyclotomicMean
