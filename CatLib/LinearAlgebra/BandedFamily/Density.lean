/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.BandedFamily.Rank
public import Mathlib.Algebra.Order.Ring.Pow

/-! # Rank density on expanding regions of a lattice
-/

@[expose] public section
noncomputable section
namespace CatLib.BandedFamily
open Finset Filter
universe u

/-- The points of a set whose whole box of radius `M` lies in the set. -/
def boxInterior {ι : Type*} (R : Finset (ι → ℤ)) (M : ℕ) : Set (ι → ℤ) :=
  {σ | ∀ τ : ι → ℤ, (∀ i, |τ i - σ i| ≤ M) → τ ∈ R}

/-- The points deep inside a set are deep inside the set of its points of smaller depth. -/
theorem card_boxInterior_add_le {ι : Type*} {R R' : Finset (ι → ℤ)} {M m : ℕ}
    (h : ∀ σ, σ ∈ R' ↔ σ ∈ R ∧ σ ∈ boxInterior R m) :
    Nat.card {σ : R // (σ : ι → ℤ) ∈ boxInterior R (M + m)} ≤
      Nat.card {σ : R' // (σ : ι → ℤ) ∈ boxInterior R' M} := by
  have hmem : ∀ σ : {σ : R // (σ : ι → ℤ) ∈ boxInterior R (M + m)},
      (σ.1 : ι → ℤ) ∈ R' := fun σ =>
    (h _).2 ⟨σ.1.2, fun τ hτ => σ.2 τ fun i => (hτ i).trans (by simp)⟩
  have hin : ∀ σ : {σ : R // (σ : ι → ℤ) ∈ boxInterior R (M + m)},
      (σ.1 : ι → ℤ) ∈ boxInterior R' M := fun σ τ hτ => by
    refine (h τ).2 ⟨σ.2 τ fun i => (hτ i).trans (by simp), fun υ hυ => σ.2 υ fun i => ?_⟩
    push_cast
    exact (abs_sub_le _ (τ i) _).trans (by linarith [hυ i, hτ i])
  refine Nat.card_le_card_of_injective
    (fun σ => (⟨⟨(σ.1 : ι → ℤ), hmem σ⟩, hin σ⟩ :
      {σ : R' // (σ : ι → ℤ) ∈ boxInterior R' M})) ?_
  intro x y hxy
  exact Subtype.ext (Subtype.ext (congrArg (fun z => ((z.1 : R') : ι → ℤ)) hxy))

/-- The factor `(L / (L + 2 * w)) ^ d` tends to one. -/
theorem one_sub_le_div_pow {δ : ℝ} {L w d : ℕ} (hL : 0 < L)
    (h : 2 * (w : ℝ) * d ≤ δ * L) :
    (1 - δ) * ((L + 2 * w : ℕ) : ℝ) ^ d ≤ (L : ℝ) ^ d := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < ((L + 2 * w : ℕ) : ℝ) := by positivity
  rw [← le_div_iff₀ (by positivity), ← div_pow]
  set x : ℝ := (L : ℝ) / ((L + 2 * w : ℕ) : ℝ) with hx
  have h1 : (1 : ℝ) + d * (x - 1) ≤ x ^ d := by
    have := one_add_mul_le_pow (a := x - 1) (by
      have : 0 ≤ x := by positivity
      linarith) d
    rwa [add_sub_cancel] at this
  refine le_trans ?_ h1
  have h2 : x - 1 = -(2 * (w : ℝ)) / ((L + 2 * w : ℕ) : ℝ) := by
    rw [hx, div_sub_one hpos.ne']
    push_cast
    ring
  rw [h2]
  have h3 : (d : ℝ) * (2 * (w : ℝ)) / ((L + 2 * w : ℕ) : ℝ) ≤ δ := by
    rw [div_le_iff₀ hpos]
    have hδ : 0 ≤ δ := by
      by_contra hδ
      nlinarith [Nat.cast_nonneg (α := ℝ) w, Nat.cast_nonneg (α := ℝ) d]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) w]
  rw [mul_div_assoc', mul_neg, neg_div]
  linarith

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Arbitrarily large cubes with rank per point approaching at least `d`
at the rational function parameter. -/
def HasRankDensity (Q : BandedFamily ι κ) (d : ℝ) : Prop :=
  ∀ ε > 0, ∀ L₀ : ℕ, ∃ (σ₀ : ι → ℤ) (L : ℕ), L₀ ≤ L ∧
    (∀ σ ∈ cube σ₀ L, MvPolynomial.aeval (point (RatFunc.X : RatFunc ℂ) σ) Q.den ≠ 0) ∧
    (d - ε) * (L : ℝ) ^ Fintype.card ι ≤ (Q.block σ₀ L).rank

/-- Rank density at the generic parameter supplies a uniform lower bound
on the rank at every sufficiently large primitive root. The boundary width
`m` allows the action to hold only in the interior. -/
theorem HasRankDensity.eventually_le_finrank_range {Q : BandedFamily ι κ} {d : ℝ}
    (hQ : Q.HasRankDensity d) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (B m : ℕ) :
    ∃ M, ∀ᶠ r : ℕ in atTop, ∀ A : ℂ, IsPrimitiveRoot A (4 * r) →
      ∀ (W : Type u) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (e : (ι → ℤ) → κ → W) (f : W →ₗ[ℂ] W) (R : Finset (ι → ℤ)),
        (∀ σ ∈ R, ∀ i, |σ i| ≤ B * r) → LinearIndependent ℂ (fun x : R × κ => e x.1 x.2) →
        (∀ σ ∈ boxInterior R m, Q.ActsAt e f A σ) →
          (d - ε) * Nat.card {σ : R // (σ : ι → ℤ) ∈ boxInterior R M} -
            ε * (r : ℝ) ^ Fintype.card ι ≤ Module.finrank ℂ (LinearMap.range f) := by
  classical
  set δ := min d (ε / (d + 1))
  have hδ : 0 < δ := by positivity
  have hδd : δ ≤ d := min_le_left _ _
  have hδε : δ * (d + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  set w := Q.radius
  set a := Fintype.card ι
  obtain ⟨L₁, hL₁⟩ := exists_nat_ge (2 * (w : ℝ) * a / δ)
  obtain ⟨σ₀,L,hL,hden,hrank⟩ := hQ δ hδ (L₁+1)
  have hL0 : 0 < L := by omega
  have hLd : 2 * (w : ℝ) * a ≤ δ * L := by
    rw [div_le_iff₀ hδ] at hL₁
    rw [mul_comm δ]
    exact hL₁.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show L₁ ≤ L by omega)) hδ.le)
  set ρ : ℝ := (Q.block σ₀ L).rank / ((L + 2 * w : ℕ) : ℝ) ^ a
  have hρ : d - ε ≤ ρ := by
    refine le_trans (b := (d - δ) * (1 - δ)) (by nlinarith) ?_
    rw [le_div_iff₀ (by positivity), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (one_sub_le_div_pow hL0 hLd)
      (sub_nonneg.mpr hδd)).trans hrank
  obtain ⟨M,r₁,hrange⟩ :=
    exists_sub_le_finrank_range.{u} Q σ₀ L hL0 hden w (fun _ => Q.abs_le_radius) hε B
  refine ⟨M + m,eventually_atTop.mpr ⟨r₁,?_⟩⟩
  intro r hr A hA W _ _ _ e f R hbox hli hact
  obtain ⟨R', hR'⟩ : ∃ R' : Finset (ι → ℤ), ∀ σ, σ ∈ R' ↔ σ ∈ R ∧ σ ∈ boxInterior R m :=
    ⟨R.filter (· ∈ boxInterior R m), fun σ => mem_filter⟩
  have hR'li : LinearIndependent ℂ (fun x : R' × κ => e x.1 x.2) :=
    hli.comp (fun x : R' × κ => ((⟨x.1, ((hR' _).1 x.1.2).1⟩ : R), x.2)) fun x y hxy =>
      Prod.ext (Subtype.ext (congrArg (fun z : R × κ => (z.1 : ι → ℤ)) hxy))
        (congrArg (fun z : R × κ => z.2) hxy)
  have hran := hrange r hr A hA W e f R'
    (fun σ hσ => hbox σ ((hR' σ).1 hσ).1) hR'li
    (fun σ hσ => hact σ ((hR' σ).1 (hσ σ fun i => by simp)).2)
  have hsub := card_boxInterior_add_le (M := M) hR'
  refine le_trans (sub_le_sub ?_ le_rfl) hran
  exact (mul_le_mul_of_nonneg_right hρ (by positivity)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hsub) (by positivity))

/-- Exact cardinality of the index set for each block. -/
theorem card_cube (σ₀ : ι → ℤ) (L : ℕ) : (cube σ₀ L).card = L ^ Fintype.card ι := by
  simp [cube,Fintype.card_piFinset,Int.card_Ico]

/-- The fibre dimension is the maximal possible rank density. -/
theorem HasRankDensity.le_card {Q : BandedFamily ι κ} {d : ℝ}
    (h : Q.HasRankDensity d) : d ≤ Fintype.card κ := by
  by_contra! hlt
  obtain ⟨σ₀,L,hL,_,hr⟩ := h _ (half_pos (sub_pos.mpr hlt)) 1
  have hu := (Q.block σ₀ L).rank_le_card_width
  rw [Fintype.card_prod,Fintype.card_coe,card_cube,Nat.mul_comm] at hu
  have hp : 0 < (L : ℝ) ^ Fintype.card ι := by positivity
  have hb : d - (d - Fintype.card κ) / 2 ≤ Fintype.card κ :=
    le_of_mul_le_mul_right (hr.trans (by exact_mod_cast hu)) hp
  linarith

/-- The identity has maximal rank density. -/
theorem hasRankDensity_one [DecidableEq κ] :
    (1 : BandedFamily ι κ).HasRankDensity (Fintype.card κ) := by
  intro ε hε L
  let Q := (scalar 0 : BandedFamily ι κ)
  refine ⟨0,L,le_rfl,fun σ _ => aeval_den_scalar_ne_zero 0 RatFunc.X_ne_zero σ,?_⟩
  let f : cube (0 : ι → ℤ) L × κ → Q.cubeTargets 0 L × κ := fun x =>
    (⟨x.1,by
      apply Finset.mem_image₂.mpr
      exact ⟨x.1,x.1.2,0,by simp [Q,scalar],add_zero _⟩⟩,x.2)
  have hi : ((Q.block 0 L).submatrix f id) = 1 := by
    ext x y
    by_cases h : x.1 = y.1
    · simp [Matrix.submatrix_apply,block,Q,f,scalar,coeff,Matrix.one_apply,h,
        Prod.ext_iff,eq_comm]
    · have hn : (x.1 : ι → ℤ) ≠ (y.1 : ι → ℤ) := fun e => h (Subtype.ext e)
      simp [Matrix.submatrix_apply,block,Q,f,scalar,
        Prod.ext_iff,h,sub_eq_zero,hn]
  have hu := (Q.block 0 L).rank_submatrix_le f id
  rw [hi,Matrix.rank_one,Fintype.card_prod,Fintype.card_coe,card_cube,Nat.mul_comm] at hu
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) (by positivity)).trans
    (by exact_mod_cast hu)

end CatLib.BandedFamily
