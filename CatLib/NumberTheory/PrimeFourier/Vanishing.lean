/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:22:51 +08:00
-/
module

public import CatLib.NumberTheory.PrimeFourier.Minor
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! # Uniqueness from prescribed zeros of a prime Fourier transform -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeFourier
open AddChar
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ} (prim : IsPrimitiveRoot (ψ 1) p)

theorem power (ψ : AddChar (ZMod p) ℂ) (a : ZMod p) : ψ 1 ^ a.val = ψ a := by
  rw [← map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_one]

include prim

theorem injective : Function.Injective ψ := by
  intro a b e
  rw [← power ψ a,← power ψ b] at e
  apply ZMod.val_injective
  exact prim.pow_inj a.val_lt b.val_lt e

/-- Chebotarëv's theorem on the Fourier matrix for a prime modulus, in
the form that a vector with as many prescribed Fourier zeros as frequencies vanishes. -/
theorem vanish {I : Type*} [Fintype I] (a b : I → ZMod p)
    (ha : Function.Injective a) (hb : Function.Injective b) (v : I → ℂ)
    (h : ∀ i, ∑ j, ψ (a i * b j) * v j = 0) : v = 0 := by
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let f (k : ℕ) := if hk : k < n then (a (e ⟨k,hk⟩)).val else 0
  have hf (k : ℕ) (hk : k < n) : ψ 1 ^ f k = ψ (a (e ⟨k,hk⟩)) := by
    simp only [f,dite_eq_left hk,power]
  have inj : Set.InjOn (fun k => ψ 1 ^ f k) (Set.Iio n) := by
    intro i hi j hj eq
    dsimp only at eq
    rw [hf _ hi,hf _ hj] at eq
    exact congrArg Fin.val (e.injective (ha (injective prim eq)))
  have binj : Function.Injective (fun j : Fin n => ((b (e j)).val : ZMod p)) := by
    simp only [ZMod.natCast_zmod_val]
    exact hb.comp e.injective
  have zero := minor (Fact.out : p.Prime) prim f (fun j => (b (e j)).val) inj binj (v ∘ e)
    (by
      intro k hk
      rw [hf _ hk,← h (e ⟨k,hk⟩),← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro i _
      rw [← map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm (b (e i))]
      rfl)
  exact funext fun i => by
    obtain ⟨k,rfl⟩ := e.surjective i
    exact congrFun zero k

theorem unique {I : Type*} [Fintype I] (u : I) (a : {i // i ≠ u} → ZMod p)
    (b : I → ZMod p) (ha : Function.Injective a) (hb : Function.Injective b)
    (v w : I → ℂ) (same : v u = w u)
    (hv : ∀ i, ∑ j, ψ (a i * b j) * v j = 0)
    (hw : ∀ i, ∑ j, ψ (a i * b j) * w j = 0) : v = w := by
  have e := vanish prim a (fun j => b j.val) ha (hb.comp Subtype.val_injective)
    (fun i => v i.val - w i.val) (by
      intro i
      rw [← Finset.sum_subtype (Finset.univ.erase u) (fun j => by simp : ∀ j, j ∈ Finset.univ.erase u ↔ j ≠ u)
        (fun j => ψ (a i * b j) * (v j-w j))]
      have d := Finset.sum_erase_add Finset.univ (fun j => ψ (a i*b j)*(v j-w j)) (Finset.mem_univ u)
      rw [same,sub_self,mul_zero,add_zero] at d
      rw [d]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,hv,hw,sub_zero])
  funext i
  by_cases h : i = u
  · rwa [h]
  exact sub_eq_zero.mp (congrFun e ⟨i,h⟩)

end CatLib.PrimeFourier
