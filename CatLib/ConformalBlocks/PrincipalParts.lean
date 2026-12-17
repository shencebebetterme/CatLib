/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:41:21 +08:00
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic

/-! # Finite principal parts outside a pole bound -/

@[expose] public section
namespace CatLib.ConformalBlocks

variable {K : Type*} [Field K]

/-- Each sufficiently large pole order is realized with leading coefficient
one. The lower polar coefficients are unrestricted. This is the local input
supplied by the growth of Riemann–Roch spaces. -/
def HasEventualPoleOrders (S : Submodule K (LaurentSeries K)) (N : ℕ) : Prop :=
  ∀ n : ℕ, N < n → ∃ w ∈ S, w.coeff (-(n:ℤ)) = 1 ∧ ∀ i < -(n:ℤ), w.coeff i = 0

/-- Realizing an order needs no prescribed leading scalar: rescaling by its
inverse supplies the normalized leading coefficient. -/
theorem hasEventualPoleOrders_of_order (S : Submodule K (LaurentSeries K)) (N : ℕ)
    (h : ∀ n : ℕ, N < n → ∃ w ∈ S, w.order = -(n:ℤ)) : HasEventualPoleOrders S N := by
  intro n hn
  obtain ⟨w,hw,ho⟩ := h n hn
  have hnz : w ≠ 0 := by
    intro e
    rw [e, HahnSeries.order_zero] at ho
    omega
  have hc : w.coeff w.order ≠ 0 := fun e ↦ hnz (HahnSeries.coeff_order_eq_zero.mp e)
  refine ⟨(w.coeff w.order)⁻¹ • w, S.smul_mem _ hw, ?_, ?_⟩
  · rw [← ho, HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc]
  · intro i hi
    have hz : w.coeff i = 0 := HahnSeries.coeff_eq_zero_of_lt_order (hi.trans_eq ho.symm)
    rw [HahnSeries.coeff_smul, hz, smul_zero]

/-- Eliminate a Laurent series' most singular term successively, using only
a prescribed leading coefficient at every sufficiently large pole order.
The first N polar monomials then span the quotient by S. -/
theorem principalParts_span_of_eventualPoleOrders (S : Submodule K (LaurentSeries K)) (N : ℕ)
    (hreg : ∀ v : LaurentSeries K, (∀ i < (0:ℤ), v.coeff i = 0) → v ∈ S)
    (hpole : HasEventualPoleOrders S N) :
    Submodule.span K ((fun i : ℤ ↦ S.mkQ (HahnSeries.single i (1:K))) ''
      (Finset.Ico (-(N:ℤ)) 0 : Finset ℤ)) = ⊤ := by
  let P := Submodule.span K ((fun i : ℤ ↦ S.mkQ (HahnSeries.single i (1:K))) ''
    (Finset.Ico (-(N:ℤ)) 0 : Finset ℤ))
  have reduce (n : ℕ) (v : LaurentSeries K) (hv : ∀ i < -(n:ℤ), v.coeff i = 0) :
      S.mkQ v ∈ P := by
    induction n generalizing v with
    | zero =>
      have hm := hreg v (by simpa using hv)
      rw [show S.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hm]
      exact P.zero_mem
    | succ k ih =>
      let j : ℤ := -((k+1:ℕ):ℤ)
      obtain ⟨w, hw, hlead, hlower⟩ : ∃ w : LaurentSeries K, S.mkQ w ∈ P ∧
          w.coeff j = 1 ∧ ∀ i < j, w.coeff i = 0 := by
        by_cases hk : N < k+1
        · obtain ⟨w, hw, hlead, hlower⟩ := hpole (k+1) hk
          have heq : S.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hw
          exact ⟨w, heq.symm ▸ P.zero_mem, hlead, hlower⟩
        · refine ⟨HahnSeries.single j 1, Submodule.subset_span ?_, HahnSeries.coeff_single_same _ _, ?_⟩
          · exact ⟨j, Finset.mem_Ico.mpr (by dsimp [j]; omega), rfl⟩
          · exact fun i hi ↦ HahnSeries.coeff_single_of_ne hi.ne
      have hr : S.mkQ (v - v.coeff j • w) ∈ P := by
        apply ih
        intro i hi
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
        by_cases heq : i = j
        · simp [heq, hlead]
        · have hij : i < j := by dsimp [j] at heq ⊢; omega
          simp [hv i hij, hlower i hij]
      rw [map_sub, map_smul] at hr
      simpa using P.add_mem hr (P.smul_mem (v.coeff j) hw)
  apply top_unique
  intro z _
  obtain ⟨v,rfl⟩ := S.mkQ_surjective z
  exact reduce (-v.order).toNat v (fun i hi ↦ HahnSeries.coeff_eq_zero_of_lt_order (by omega))

/-- Eventual leading-order realization, without any condition on lower
polar coefficients, suffices for finite codimension. -/
theorem finiteDimensional_principalParts_of_eventualPoleOrders (S : Submodule K (LaurentSeries K))
    (N : ℕ) (hreg : ∀ v : LaurentSeries K, (∀ i < (0:ℤ), v.coeff i = 0) → v ∈ S)
    (hpole : HasEventualPoleOrders S N) : FiniteDimensional K ((LaurentSeries K) ⧸ S) := by
  constructor
  rw [← principalParts_span_of_eventualPoleOrders S N hreg hpole]
  exact Submodule.fg_span ((Finset.Ico (-(N:ℤ)) 0).finite_toSet.image _)

/-- The number of unprescribed pole orders bounds the dimension. -/
theorem finrank_principalParts_le_of_eventualPoleOrders (S : Submodule K (LaurentSeries K))
    (N : ℕ) (hreg : ∀ v : LaurentSeries K, (∀ i < (0:ℤ), v.coeff i = 0) → v ∈ S)
    (hpole : HasEventualPoleOrders S N) : Module.finrank K ((LaurentSeries K) ⧸ S) ≤ N := by
  classical
  let s : Finset ℤ := Finset.Ico (-(N:ℤ)) 0
  let f := fun i : ℤ ↦ S.mkQ (HahnSeries.single i (1:K))
  have hs := principalParts_span_of_eventualPoleOrders S N hreg hpole
  change Submodule.span K (f '' (s : Set ℤ)) = ⊤ at hs
  rw [← finrank_top K, ← hs]
  refine (finrank_span_le_ncard _ (s.finite_toSet.image f)).trans ?_
  have hi := Set.ncard_image_le (f:=f) s.finite_toSet
  rw [Set.ncard_coe_finset] at hi
  simpa only [s, Int.card_Ico, zero_sub, neg_neg, Int.toNat_natCast] using hi

/-- The stronger pure-monomial hypothesis also gives this spanning conclusion. -/
theorem principalParts_span_quotient (S : Submodule K (LaurentSeries K)) (N : ℕ)
    (hreg : ∀ v : LaurentSeries K, (∀ i < (0:ℤ), v.coeff i = 0) → v ∈ S)
    (hpole : ∀ i : ℤ, i < -(N:ℤ) → HahnSeries.single i (1:K) ∈ S) :
    Submodule.span K ((fun i : ℤ ↦ S.mkQ (HahnSeries.single i (1:K))) ''
      (Finset.Ico (-(N:ℤ)) 0 : Finset ℤ)) = ⊤ := by
  apply principalParts_span_of_eventualPoleOrders S N hreg
  intro n hn
  exact ⟨_, hpole (-(n:ℤ)) (by omega), HahnSeries.coeff_single_same _ _,
    fun _ hi ↦ HahnSeries.coeff_single_of_ne hi.ne⟩

/-- A uniform pole bound implies finite codimension without any further
hypotheses on the formal Laurent expansions. -/
theorem finiteDimensional_principalParts_quotient (S : Submodule K (LaurentSeries K)) (N : ℕ)
    (hreg : ∀ v : LaurentSeries K, (∀ i < (0:ℤ), v.coeff i = 0) → v ∈ S)
    (hpole : ∀ i : ℤ, i < -(N:ℤ) → HahnSeries.single i (1:K) ∈ S) :
    FiniteDimensional K ((LaurentSeries K) ⧸ S) := by
  constructor
  rw [← principalParts_span_quotient S N hreg hpole]
  exact Submodule.fg_span ((Finset.Ico (-(N:ℤ)) 0).finite_toSet.image _)

/-- In the elliptic coordinate t=exp(w)−1 the holomorphic differential dw
is dt/(1+t). Its residue pairing with every pure polar monomial is nonzero. -/
theorem ellipticCoordinate_pole_residue (n : ℕ) :
    (HahnSeries.single (-(n:ℤ)-1) (1:ℂ) *
      ((PowerSeries.derivative (PowerSeries.log ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)).coeff (-1) =
      (-1 : ℂ)^n := by
  rw [HahnSeries.coeff_single_mul, one_mul, show (-1 : ℤ) - (-(n:ℤ)-1) = n by omega,
    LaurentSeries.coeff_coe_powerSeries, PowerSeries.derivative_log, PowerSeries.coeff_mk]

/-- Any space annihilated by this residue functional misses every pure pole.
For the elliptic curve the global residue theorem gives this vanishing on
global functions plus regular series. -/
theorem ellipticCoordinate_pole_not_mem (S : Submodule ℂ (LaurentSeries ℂ))
    (h : ∀ f ∈ S, (f * ((PowerSeries.derivative (PowerSeries.log ℂ) : PowerSeries ℂ) :
      LaurentSeries ℂ)).coeff (-1) = 0) (n : ℕ) :
    HahnSeries.single (-(n:ℤ)-1) (1:ℂ) ∉ S := by
  intro hm
  have hz := h _ hm
  rw [ellipticCoordinate_pole_residue] at hz
  exact (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0)) hz

end CatLib.ConformalBlocks
