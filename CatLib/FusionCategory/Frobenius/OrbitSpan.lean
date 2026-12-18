/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:27:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SixEigenvectors
public import CatLib.FusionCategory.Frobenius.TripleRank

/-! # Rational dimension of the span of an orbit

The action on the span of the signed dimensions can be much smaller
than the action on the labels. Two suitable actors force dimension
at least six even on this smaller space.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover Finset Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem six_of_stable_span (W : Submodule ℚ ℂ) [FiniteDimensional ℚ W] [Nontrivial W]
    (z t : ℂ) (mz : ∀ w ∈ W, z * w ∈ W) (nt : ∀ w ∈ W, t * w ∈ W)
    (σ ρ : ℂ ≃ₐ[ℚ] ℂ) (move : (σ^2) z ≠ z) (fix : σ t = t) (other : ρ t ≠ t) :
    6 ≤ finrank ℚ W := by
  let J := Fin (finrank ℚ W)
  let : Nonempty J := ⟨⟨0,finrank_pos⟩⟩
  let E := finBasis ℚ W
  let v (i : J) : ℂ := (E i).val
  have nv (i : J) : v i ≠ 0 := fun e => E.ne_zero i (Subtype.ext e)
  have matrix (a : ℂ) (stable : ∀ w ∈ W, a * w ∈ W) :
      ∃ M : J → J → ℚ, ∀ i, ∑ j, (M i j : ℂ) * v j = a * v i := by
    let y (i : J) : W := ⟨a * v i,stable _ (E i).property⟩
    refine ⟨fun i j => E.repr (y i) j,fun i => ?_⟩
    have h := congrArg W.subtype (E.sum_repr (y i))
    simp only [map_sum,map_smul,Rat.smul_def] at h
    exact h
  obtain ⟨M,m⟩ := matrix z mz
  obtain ⟨N,n⟩ := matrix t nt
  simpa only [J,Fintype.card_fin] using six_of_two_actors v nv M N z t m n σ ρ move fix other

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

def orbitSpan (n : ℕ) (x : I) : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range (fun i : ↥(univ.filter (· ∈ piece C n x)) => d i.val))

instance finiteOrbitSpan (n : ℕ) (x : I) : FiniteDimensional ℚ (orbitSpan n x) := by
  unfold orbitSpan
  exact FiniteDimensional.span_of_finite ℚ (Set.finite_range _)

instance nontrivialOrbitSpan (n : ℕ) (x : I) : Nontrivial (orbitSpan n x) := by
  have hx : d x ∈ orbitSpan n x := Submodule.subset_span
    ⟨⟨x,mem_filter.mpr ⟨mem_univ _,(piece_eq_iff n x x).mp rfl⟩⟩,rfl⟩
  exact ⟨⟨⟨_,hx⟩,0,fun e => (signed_weights C).nonzero x (congrArg Subtype.val e)⟩⟩

theorem orbitSpan_stable {n : ℕ} (x : I) {a : I} (ha : a ∈ (B).upperCentralSeries n) :
    ∀ w ∈ orbitSpan n x, d a * w ∈ orbitSpan n x := by
  intro w hw
  unfold orbitSpan at hw
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [← (signed_weights C).row]
    apply Submodule.sum_mem
    intro j _
    by_cases nz : (signedCoefficient C a i.val j : ℂ) = 0
    · rw [nz,zero_mul]; exact Submodule.zero_mem _
    have mem : j ∈ piece C n x := trans (B) (closed_stage (B) n)
      (mem_filter.mp i.property).2 ⟨a,ha,(signed_weights C).support a i.val j nz⟩
    have hj : d j ∈ orbitSpan n x := Submodule.subset_span
      ⟨⟨j,mem_filter.mpr ⟨mem_univ _,mem⟩⟩,rfl⟩
    simpa only [Rat.smul_def,Rat.cast_intCast] using
      (orbitSpan n x).smul_mem (signedCoefficient C a i.val j : ℚ) hj
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ h k => rw [mul_add]; exact Submodule.add_mem _ h k
  | smul c a _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

theorem span_le_piece (n : ℕ) (x : I) :
    finrank ℚ (orbitSpan n x) ≤ (univ.filter (· ∈ piece C n x)).card := by
  rw [← Fintype.card_coe]
  exact finrank_range_le_card (R := ℚ)
    (fun i : ↥(univ.filter (· ∈ piece C n x)) => d i.val)

end CatLib.Frobenius.Tower
