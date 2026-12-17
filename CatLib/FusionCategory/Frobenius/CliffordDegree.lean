/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:34:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Divisibility of the dimension on restriction to a normal subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (H : Subgroup G) [hn : H.Normal]
local notation "σ" => ρ.comp H.subtype

omit hn in
private theorem translate_le (irr : ρ.IsIrreducible) (U W : Subrepresentation σ) (hu : U ≠ ⊥)
    (le : ∀ g, U.toSubmodule.map (ρ g) ≤ W.toSubmodule) : W = ⊤ := by
  let L : Subrepresentation ρ := {
    toSubmodule := ⨅ g : G, W.toSubmodule.comap (ρ g)
    apply_mem_toSubmodule := by
      intro g x hx
      rw [Submodule.mem_iInf] at hx ⊢
      intro a
      change ρ a (ρ g x) ∈ W
      rw [← End.mul_apply,← map_mul]
      exact hx (a*g) }
  have sub : U.toSubmodule ≤ L.toSubmodule := by
    intro x hx
    change x ∈ ⨅ g : G, W.toSubmodule.comap (ρ g)
    rw [Submodule.mem_iInf]
    exact fun g => le g ⟨x,hx,rfl⟩
  rcases eq_bot_or_eq_top L with e|e
  · rw [e] at sub
    exact (hu (bot_unique sub)).elim
  apply top_unique
  intro x _
  have hx : x ∈ L.toSubmodule := by rw [e]; trivial
  change x ∈ ⨅ g : G, W.toSubmodule.comap (ρ g) at hx
  rw [Submodule.mem_iInf] at hx
  have t : ρ 1 x ∈ W := hx 1
  simpa using t

/-- Enlarge a partial sum by a disjoint translate of one simple constituent. -/
theorem normal_degree [FiniteDimensional K V] (irr : ρ.IsIrreducible)
    (U : Subrepresentation σ) (atom : IsAtom U) :
    finrank K U.toSubmodule ∣ finrank K V := by
  suffices ∀ W : Subrepresentation σ, finrank K U.toSubmodule ∣ finrank K W.toSubmodule →
      finrank K U.toSubmodule ∣ finrank K V from this U (dvd_refl _)
  intro W dvd
  induction he : finrank K V - finrank K W.toSubmodule using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases all : ∀ g, U.toSubmodule.map (ρ g) ≤ W.toSubmodule
    · rw [translate_le ρ H irr U W atom.1 all] at dvd
      change _ ∣ finrank K (⊤ : Submodule K V) at dvd
      rwa [finrank_top] at dvd
    push Not at all
    obtain ⟨g,ng⟩ := all
    let L : Subrepresentation σ := {
      toSubmodule := W.toSubmodule.comap (ρ g)
      apply_mem_toSubmodule := by
        intro a v hv
        have z : ρ (g * a.val * g⁻¹) (ρ g v) ∈ W :=
          W.apply_mem_toSubmodule ⟨_,hn.conj_mem _ a.property g⟩ hv
        rw [← End.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,End.mul_apply] at z
        exact z }
    have lt : U ⊓ L < U := lt_of_le_of_ne inf_le_left fun e =>
      ng (Submodule.map_le_iff_le_comap.mpr (show U ≤ L from inf_eq_left.mp e))
    let P : Subrepresentation σ := {
      toSubmodule := U.toSubmodule.map (ρ g)
      apply_mem_toSubmodule := by
        rintro a _ ⟨v,hv,rfl⟩
        refine ⟨ρ (g⁻¹ * a.val * g) v,U.apply_mem_toSubmodule
          ⟨_,by have t := hn.conj_mem _ a.property g⁻¹; rw [inv_inv] at t; exact t⟩ hv,?_⟩
        rw [← End.mul_apply,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,map_mul]
        rfl }
    have dis : P.toSubmodule ⊓ W.toSubmodule = ⊥ := by
      apply bot_unique
      rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
      have e : x ∈ U ⊓ L := ⟨hx,hy⟩
      rw [atom.2 _ lt] at e
      rw [show x = 0 from e,map_zero]
      exact Submodule.zero_mem _
    have inj : Function.Injective (ρ g) := by
      intro x y e
      have z := congrArg (ρ g⁻¹) e
      rwa [← End.mul_apply,← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply,End.one_apply] at z
    have dim : finrank K U.toSubmodule = finrank K P.toSubmodule :=
      (Submodule.equivMapOfInjective _ inj _).finrank_eq
    have add := Submodule.finrank_sup_add_finrank_inf_eq P.toSubmodule W.toSubmodule
    rw [dis,finrank_bot,add_zero,← dim] at add
    have grow : W.toSubmodule < (P ⊔ W).toSubmodule :=
      lt_of_le_of_ne le_sup_right (fun e => ng (sup_eq_right.mp e.symm))
    refine ih _ ?_ (P ⊔ W) ?_ rfl
    · have := Submodule.finrank_lt_finrank_of_lt grow
      have := (P ⊔ W).toSubmodule.finrank_le
      omega
    change _ ∣ finrank K (P.toSubmodule ⊔ W.toSubmodule : Submodule K V)
    rw [add]
    exact dvd_add (dvd_refl _) dvd

end CatLib.Frobenius.Constituent
