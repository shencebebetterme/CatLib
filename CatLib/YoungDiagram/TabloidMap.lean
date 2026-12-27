/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:56:04 +08:00
-/
module

public import CatLib.YoungDiagram.PolytabloidSimple
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # From tabloid vectors to Specht modules

A representation containing a row-fixed vector and a column-alternating
vector for the same diagram receives a nonzero map from the polytabloid
module as soon as the first vector generates the second.
-/

@[expose] public section
noncomputable section
namespace YoungDiagram
open Equiv MonoidAlgebra
open scoped MonoidAlgebra
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
  (ρ : ℚ[Perm (Fin n)] →ₐ[ℚ] Module.End ℚ V)
local notation "π" => Representation.placePermutationFun ℚ n ℕ

/-- A linear map on the permutation module obtained by averaging a vector. -/
def tabloidMap (r : Fin n → ℕ) (v : V) : ℚ[Fin n → ℕ] →ₗ[ℚ] V where
  toFun z := ∑ σ : Perm (Fin n), z.coeff (r ∘ σ.symm) • ρ (of ℚ _ σ) v
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem tabloidMap_perm (r : Fin n → ℕ) (v : V) (σ : Perm (Fin n))
    (z : ℚ[Fin n → ℕ]) :
    tabloidMap ρ r v (π σ z) = ρ (of ℚ _ σ) (tabloidMap ρ r v z) := by
  simp only [tabloidMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    coeff_placePermutationFun]
  refine Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ fun τ => ?_
  rw [Equiv.coe_mulLeft, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel_left]
  congr 2

theorem tabloidMap_intertwines (r : Fin n → ℕ) (v : V)
    (a : ℚ[Perm (Fin n)]) (z : ℚ[Fin n → ℕ]) :
    tabloidMap ρ r v ((π).asAlgebraHom a z) = ρ a (tabloidMap ρ r v z) := by
  induction a using MonoidAlgebra.induction_on with
  | of σ => rw [Representation.asAlgebraHom_of, tabloidMap_perm]
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, map_add, hx, hy]; rfl
  | smul c x hx => rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, hx]; rfl

theorem tabloidMap_single (r : Fin n → ℕ) (v : V)
    (hv : ∀ σ : Perm (Fin n), (∀ a, r (σ a) = r a) → ρ (of ℚ _ σ) v = v) :
    tabloidMap ρ r v (single r 1) =
      ((Finset.univ.filter fun σ : Perm (Fin n) => ∀ a, r (σ a) = r a).card : ℚ) • v := by
  classical
  simp only [tabloidMap, LinearMap.coe_mk, AddHom.coe_mk, coeff_single, Finsupp.single_apply]
  rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hh : r = r ∘ σ.symm ↔ ∀ a, r (σ a) = r a := by
    constructor
    · intro h a
      simpa using congrFun h (σ a)
    · intro h
      funext a
      simpa using h (σ.symm a)
  simp only [hh]
  split_ifs with h
  · rw [one_smul, hv σ h]
  · rw [zero_smul]

theorem sign_column_sum (g : Fin n → ℕ) (v : V)
    (hv : ∀ σ : Perm (Fin n), (∀ a, g (σ a) = g a) →
      ρ (of ℚ _ σ) v = signRat n σ • v) :
    ρ (fibreSum (signRat n) g) v =
      ((Finset.univ.filter fun σ : Perm (Fin n) => ∀ a, g (σ a) = g a).card : ℚ) • v := by
  rw [fibreSum, map_sum, LinearMap.sum_apply, Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hs : signRat n σ⁻¹ = signRat n σ := by simp [signRat]
  rw [map_smul, LinearMap.smul_apply, hv _ (Finset.mem_filter.mp hσ).2, smul_smul]
  nth_rw 1 [← hs]
  rw [← map_mul, inv_mul_cancel, map_one, one_smul]

variable (μ : YoungDiagram)
local notation "N" => μ.cells.card
local notation "ψ" => Representation.placePermutationFun ℚ N ℕ

theorem column_sum_application (s t : μ.cells ≃ Fin N) (x : ℚ[Perm (Fin N)]) :
    (ψ).asAlgebraHom (fibreSum (signRat _) (μ.entryCol t))
        ((ψ).asAlgebraHom x (single (μ.tabloid s) 1)) ∈
      (μ.spechtSubrep ℚ).toSubmodule := by
  induction x using MonoidAlgebra.induction_on with
  | of σ =>
    rw [Representation.asAlgebraHom_of, placePermutationFun_single]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (μ.fibreSum_single_mem_line (s.trans σ) t)
    exact hc ▸ Submodule.smul_mem _ c (Submodule.subset_span
      ⟨t, rfl⟩ : μ.polytabloid ℚ t ∈ (μ.spechtSubrep ℚ).toSubmodule)
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, map_add]
    exact add_mem hx hy
  | smul c x hx =>
    rw [map_smul, LinearMap.smul_apply, map_smul]
    exact Submodule.smul_mem _ _ hx

theorem tabloidMap_nonzero (σ : ℚ[Perm (Fin N)] →ₐ[ℚ] Module.End ℚ V)
    (s t : μ.cells ≃ Fin N) (v w : V) (hw : w ≠ 0)
    (hs : ∀ g : Perm (Fin N), (∀ a, μ.tabloid s (g a) = μ.tabloid s a) → σ (of ℚ _ g) v = v)
    (ht : ∀ g : Perm (Fin N), (∀ a, μ.entryCol t (g a) = μ.entryCol t a) →
      σ (of ℚ _ g) w = signRat N g • w)
    (x : ℚ[Perm (Fin N)]) (hx : σ x v = w) :
    ∃ y : (μ.spechtSubrep ℚ).toSubmodule, tabloidMap σ (μ.tabloid s) v y ≠ 0 := by
  have hn (g : Fin N → ℕ) :
      ((Finset.univ.filter fun τ : Perm (Fin N) => ∀ a, g (τ a) = g a).card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun _ => rfl⟩⟩).ne'
  refine ⟨⟨_, μ.column_sum_application s t x⟩, ?_⟩
  rw [tabloidMap_intertwines, tabloidMap_intertwines, tabloidMap_single _ _ _ hs,
    map_smul, hx, map_smul, sign_column_sum _ _ _ ht]
  exact smul_ne_zero (hn _) (smul_ne_zero (hn _) hw)

/-- A full representation with the row and column characters of a given
diagram is equivalent to its polytabloid representation. -/
theorem exists_spechtEquiv (σ : ℚ[Perm (Fin N)] →ₐ[ℚ] Module.End ℚ V)
    (hσ : Function.Surjective σ) (s t : μ.cells ≃ Fin N) (v w : V) (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : ∀ g : Perm (Fin N), (∀ a, μ.tabloid s (g a) = μ.tabloid s a) → σ (of ℚ _ g) v = v)
    (ht : ∀ g : Perm (Fin N), (∀ a, μ.entryCol t (g a) = μ.entryCol t a) →
      σ (of ℚ _ g) w = signRat N g • w) :
    ∃ e : (μ.spechtSubrep ℚ).toSubmodule ≃ₗ[ℚ] V, ∀ g y,
      e ((μ.spechtSubrep ℚ).toRepresentation g y) = σ (of ℚ _ g) (e y) := by
  have orbit (u : V) (hu : u ≠ 0) (z : V) : ∃ x, σ x u = z := by
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hu
    obtain ⟨a, ha⟩ := hσ (φ.smulRight z)
    exact ⟨a, by rw [ha, LinearMap.smulRight_apply, hφ, one_smul]⟩
  obtain ⟨x, hx⟩ := orbit v hv w
  obtain ⟨y, hy⟩ := μ.tabloidMap_nonzero σ s t v w hw hs ht x hx
  let W := (μ.spechtSubrep ℚ).toSubmodule
  let F := tabloidMap σ (μ.tabloid s) v
  let f := F.comp W.subtype
  have hi : Function.Injective f := by
    have h := μ.spechtSubrep_eq_bot_or_eq_top (W ⊓ LinearMap.ker F) inf_le_left
      (fun g z hz => ⟨(μ.spechtSubrep ℚ).apply_mem_toSubmodule g hz.1,
        LinearMap.mem_ker.mpr (by
          unfold F
          rw [tabloidMap_perm, show tabloidMap σ (μ.tabloid s) v z = 0 from hz.2, map_zero])⟩)
    rcases h with h|h
    · apply LinearMap.ker_eq_bot.mp
      refine (Submodule.eq_bot_iff _).mpr fun z hz => Subtype.ext ?_
      exact (Submodule.eq_bot_iff _).mp h z ⟨z.2, hz⟩
    exact (hy (show y.val ∈ W ⊓ LinearMap.ker F from h.symm ▸ y.2).2).elim
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨a, ha⟩ := orbit (F y) hy z
    have hmem : (ψ).asAlgebraHom a y ∈ W := (μ.spechtSubrep ℚ).asSubmodule.smul_mem a y.2
    exact ⟨⟨_, hmem⟩, (tabloidMap_intertwines σ (μ.tabloid s) v a y).trans ha⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi, hsurj⟩, fun g y => tabloidMap_perm σ (μ.tabloid s) v g y⟩

end YoungDiagram
