/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:28:28 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicDecay
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Noetherian.Basic

/-! # Stabilizing the multiplicative relations of a tuple of roots -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter
open scoped Classical
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] (U : Ultrafilter ℕ)
  (u : ℕ → ι → ℂ) (ne : ∀ n i, u n i ≠ 0)

def mon (v : ι → ℂ) (e : ι → ℤ) := ∏ i, v i ^ e i

def relations (ne : ∀ n i, u n i ≠ 0) : AddSubgroup (ι → ℤ) where
  carrier := {e | ∃ c, ∀ᶠ n in U, mon (u n) e = c}
  zero_mem' := ⟨1, Eventually.of_forall fun n => by simp [mon]⟩
  add_mem' := by
    rintro a b ⟨x, h⟩ ⟨y, k⟩
    refine ⟨x * y, ?_⟩
    filter_upwards [h, k] with n hn kn
    rw [← hn, ← kn]
    simp only [mon, Pi.add_apply, zpow_add₀ (ne n _), prod_mul_distrib]
  neg_mem' := by
    rintro a ⟨x, h⟩
    refine ⟨x⁻¹, ?_⟩
    filter_upwards [h] with n hn
    simp [← hn, mon, prod_inv_distrib]

def atPoint (ne : ∀ n i, u n i ≠ 0) (k : ℕ) : AddSubgroup (ι → ℤ) where
  carrier := {e | ∀ᶠ n in U, mon (u n) e = mon (u k) e}
  zero_mem' := Eventually.of_forall fun n => by simp [mon]
  add_mem' := by
    intro a b h g
    filter_upwards [h, g] with n hn gn
    simp only [mon, Pi.add_apply, zpow_add₀ (ne _ _), prod_mul_distrib]
    rw [show ∏ i, u n i ^ a i = _ from hn, show ∏ i, u n i ^ b i = _ from gn]
    rfl
  neg_mem' := by
    intro a h
    filter_upwards [h] with n hn
    simp only [mon, Pi.neg_apply, zpow_neg, prod_inv_distrib]
    exact congrArg Inv.inv hn

/-- One index works simultaneously for all constant Laurent monomials,
including the ratios in every tensor power. -/
theorem stabilize : ∀ᶠ k in U, relations U u ne ≤ atPoint U u ne k := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (relations U u ne).toIntSubmodule
  have h : ∀ᶠ k in U, ∀ e ∈ s, e ∈ atPoint U u ne k := by
    apply (eventually_all_finset s).mpr
    intro e he
    have mem : e ∈ (relations U u ne).toIntSubmodule :=
      hs ▸ Submodule.subset_span (show e ∈ (s : Set (ι → ℤ)) from he)
    obtain ⟨c, hc⟩ := (show ∃ c, ∀ᶠ n in U, mon (u n) e = c from mem)
    filter_upwards [hc] with k hk
    exact hc.mono fun n hn => hn.trans hk.symm
  filter_upwards [h] with k hk
  change (relations U u ne).toIntSubmodule ≤ (atPoint U u ne k).toIntSubmodule
  rw [← hs, Submodule.span_le]
  exact fun e he => hk e he

def power (v : ι → ℂ) (a : ι → ℕ) := ∏ i, v i ^ a i

theorem stable_ratio (k : ℕ) (h : relations U u ne ≤ atPoint U u ne k)
    (a b : ι → ℕ) (c : ℂ) (hc : ∀ᶠ n in U, power (u n) a / power (u n) b = c) :
    power (u k) a / power (u k) b = c := by
  let e := fun i => (a i : ℤ) - b i
  have eq (n) : mon (u n) e = power (u n) a / power (u n) b := by
    simp only [e, mon, power, zpow_sub₀ (ne n _), zpow_natCast, prod_div_distrib]
  have mem : e ∈ relations U u ne := ⟨c, hc.mono fun n hn => (eq n).trans hn⟩
  have ev : ∀ᶠ n in U, mon (u n) e = mon (u k) e := h mem
  obtain ⟨n, he, hn⟩ := (ev.and hc).exists
  rw [← eq, ← he, eq, hn]

theorem power_root {D : ℕ} {v : ι → ℂ} (h : ∀ i, v i ^ D = 1) (a : ι → ℕ) :
    power v a ^ D = 1 := by
  rw [power, ← prod_pow]
  exact prod_eq_one fun i _ => by rw [pow_right_comm, h, one_pow]

theorem card_bound (d : ℕ) :
    (piAntidiag (univ : Finset ι) d).card ≤ (d + 1) ^ Fintype.card ι := by
  let S := piAntidiag (univ : Finset ι) d
  have le (a : S) (i : ι) : a.val i ≤ d := by
    have h := (mem_piAntidiag.mp a.property).1
    exact (single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq h
  let f : S → ι → Fin (d + 1) := fun a i => ⟨a.val i, Nat.lt_succ_of_le (le a i)⟩
  have inj : Function.Injective f := fun a b e => Subtype.ext (funext fun i =>
    congrArg Fin.val (congrFun e i))
  simpa [S, Fintype.card_fun] using Fintype.card_le_of_injective f inj

end CatLib.CyclotomicMean
