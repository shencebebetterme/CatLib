/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:37:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SurvivorRank

/-! # Successive residue fields of the adjoint tower -/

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
open FiniteField
variable [Fact l.Prime] [Algebra (ZMod l) K] [Finite K] {χ : SimpleClass C → K}

theorem actor_degree_dvd (h : ResidueCharacter V χ) (n k : ℕ)
    (fix : ∀ a ∈ T n, χ a ^ (l ^ k) = χ a) :
    finrank (ZMod l) (actorField l χ n) ∣ k := by
  let E := actorField l χ n
  let σ := frobeniusAlgHom (ZMod l) K ^ k
  have fixed (z : K) (hz : z ∈ E.toSubalgebra.toSubmodule) : σ z = z := by
    rw [show E = actorField l χ n from rfl,actor_span l h] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      unfold σ
      rw [AlgHom.coe_pow,coe_frobeniusAlgHom,pow_iterate,ZMod.card]
      exact fix a.val a.property
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add,ha,hb]
    | smul c x _ hx => rw [map_smul,hx]
  rw [← orderOf_frobeniusAlgHom,orderOf_dvd_iff_pow_eq_one]
  apply AlgHom.ext
  intro x
  have eq := fixed x x.property
  unfold σ at eq
  rw [AlgHom.coe_pow,coe_frobeniusAlgHom,pow_iterate] at eq
  rw [AlgHom.coe_pow,coe_frobeniusAlgHom,pow_iterate,AlgHom.one_apply]
  exact Subtype.ext eq

omit [Finite K] in
theorem actor_square_mem (h : ResidueCharacter V χ) {n : ℕ}
    {a : I} (ha : a ∈ T n) : χ a ^ 2 ∈ actorField l χ (n+1) := by
  rw [show χ a ^ 2 = χ a * χ (fusionDualClass ℂ a) by rw [h.dual,pow_two],h.mul]
  apply sum_mem
  intro j _
  by_cases e : N a.rep (fusionDualClass ℂ a).rep j.rep = 0
  · simp [e]
  have occ : (B).Occurs a (fusionDualClass ℂ a) j := (Perron.occurs ..).mpr
    (by unfold Perron.N; exact Nat.cast_ne_zero.mpr e)
  have mem : j ∈ T (n+1) := BasedRingData.Generated.of_mem ⟨a,ha,occ⟩
  exact mul_mem (IntermediateField.natCast_mem _ _) (subset_adjoin _ _ ⟨⟨j,mem⟩,rfl⟩)

theorem actor_tower (h : ResidueCharacter V χ) (n : ℕ) :
    let k := fun m => finrank (ZMod l) (actorField l χ m)
    k (n+1) ∣ k n ∧ k n ∣ k (n+1) * 2 ∧ (l = 2 → k n = k (n+1)) := by
  let k := fun m => finrank (ZMod l) (actorField l χ m)
  have dvd : k (n+1) ∣ k n := actor_degree_dvd h _ _ fun a ha =>
    actor_period (ad_le (B) (closed_stage (B) (n+1)) ha)
  let σ := frobeniusAlgHom (ZMod l) K ^ k (n+1)
  have val (x : K) : σ x = x ^ (l ^ k (n+1)) := by
    unfold σ
    rw [AlgHom.coe_pow,coe_frobeniusAlgHom,pow_iterate,ZMod.card]
  have sq (a : I) (ha : a ∈ T n) : σ (χ a) ^ 2 = χ a ^ 2 := by
    let E := actorField l χ (n+1)
    let b : E := ⟨_,actor_square_mem h ha⟩
    let := Fintype.ofFinite E
    have eq := pow_card b
    rw [Module.card_eq_pow_finrank (K := ZMod l),ZMod.card] at eq
    rw [← map_pow,val]
    exact congrArg (fun x : E => (x : K)) eq
  refine ⟨dvd,actor_degree_dvd h n _ ?_,fun e => Nat.dvd_antisymm (actor_degree_dvd h n _ ?_) dvd⟩
  · intro a ha
    have fix : σ (σ (χ a)) = χ a := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq a ha) with z|z
      · rw [z,z]
      rw [z,map_neg,z,neg_neg]
    rw [val,val,← pow_mul,← pow_add] at fix
    rw [mul_two]
    exact fix
  intro a ha
  rw [← val]
  have two : (2 : K) = 0 := by
    have z := congrArg (algebraMap (ZMod l) K) (CharP.cast_eq_zero (ZMod l) l)
    rw [map_natCast,map_zero,e] at z
    exact_mod_cast z
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq a ha) with z|z
  · exact z
  rw [z,neg_eq_iff_add_eq_zero,← two_mul,two,zero_mul]

end CatLib.Frobenius.Tower.PrimeOrbit
