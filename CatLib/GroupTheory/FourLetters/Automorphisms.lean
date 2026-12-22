/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:02:51 +08:00
-/
module

public import CatLib.GroupTheory.FourLetters.Support
public import CatLib.GroupTheory.OuterCohomology
public import Mathlib.Data.Finite.Perm

/-! # Automorphisms on the four Sylow subgroups of order three -/

@[expose] public section
noncomputable section
namespace CatLib.FourLetters
open Equiv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Frame
open MulAction
open scoped Classical
variable {G : Type} [Group G] [Finite G] (d : Frame G)
local notation "T" => Sylow 3 G
include d

theorem four : Nat.card (T) = 4 := by
  let P : T := Classical.arbitrary _
  have t : Nat.card P = 3 := by
    rw [P.card_eq_multiplicity]
    obtain ⟨n,p,q,r⟩ : ∃ n : ℕ, Nat.card G = 3*n ∧ n ≠ 0 ∧ ¬ 3 ∣ n := by
      rcases d.size with s|s
      · exact ⟨4,s,by decide,by decide⟩
      · exact ⟨8,s,by decide,by decide⟩
    rw [p,Nat.factorization_mul (by decide) q,Finsupp.add_apply,
      Nat.Prime.factorization_self (by decide),Nat.factorization_eq_zero_of_not_dvd r]
    rfl
  have i := P.toSubgroup.card_mul_index
  rw [t] at i
  have b : P.toSubgroup.index ∣ 8 := by
    rcases d.size with s|s
    · rw [show P.toSubgroup.index = 4 by omega]; decide
    · rw [show P.toSubgroup.index = 8 by omega]
  have cases : ∀ n : ℕ, n ∣ 8 → n ≡ 1 [MOD 3] → n=1 ∨ n=4 := by
    intro n u q
    have l := Nat.le_of_dvd (by decide : 0 < 8) u
    interval_cases n <;> revert u q <;> decide
  refine (cases _ (P.card_dvd_index.trans b) (card_sylow_modEq_one 3 G)).resolve_left fun c => ?_
  have := (Nat.card_eq_one_iff_unique.mp c).1
  have ne : P.toSubgroup ≠ ⊥ := by
    intro h
    change Nat.card P.toSubgroup = 3 at t
    rw [h,Subgroup.card_bot] at t
    contradiction
  have e := Subgroup.card_dvd_of_le (d.minimal _ ne)
  rw [d.card,t] at e
  contradiction

theorem faithful_sylow : Function.Injective (toPermHom G (T)) := by
  let K := (toPermHom G (T)).ker
  let P : T := Classical.arbitrary _
  have sub : K ≤ Subgroup.normalizer (P : Set G) := fun _ hg =>
    Sylow.smul_eq_iff_mem_normalizer.mp (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) P)
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra h
  have t := Subgroup.card_dvd_of_le ((d.minimal K h).trans sub)
  rw [d.card] at t
  have e := (Subgroup.normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer,d.four] at e
  rcases d.size with s|s <;> omega

omit d [Finite G] in
theorem sylow_conj (g : G) :
    toPermHom G (T) g = toPermHom (MulAut G) (T) (MulAut.conj g) :=
  Equiv.ext fun _ => Sylow.smul_def

theorem aut_injective : Function.Injective (toPermHom (MulAut G) (T)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro p h
  ext g
  apply d.faithful_sylow
  have e : MulAut.conj (p g) = p * MulAut.conj g * p⁻¹ := by
    ext a
    simp [MulAut.conj_apply]
  rw [sylow_conj,sylow_conj,MulAut.one_apply,e,map_mul,map_mul,map_inv,h,one_mul,inv_one,mul_one]

theorem outer_size (l : 24 ≤ Nat.card (MulAut G)) : Nat.card (OuterAut G) * Nat.card G = 24 := by
  have u := Nat.card_le_card_of_injective _ d.aut_injective
  rw [Nat.card_perm,d.four] at u
  have e : Function.Injective (MulAut.conj (G := G)) :=
    fun _ _ h => d.faithful_sylow (by rw [sylow_conj,sylow_conj,h])
  have v := (MulAut.conj (G := G)).range.index_mul_card
  rw [← Nat.card_congr (MonoidHom.ofInjective e).toEquiv] at v
  exact v.trans (le_antisymm u l)

end Frame
theorem symm_outer : Nat.card (OuterAut S) = 1 := by
  have l : Function.Injective (MulAut.conj (G := S)) :=
    fun _ _ h => symm.faithful_sylow (by rw [Frame.sylow_conj,Frame.sylow_conj,h])
  have t := symm.outer_size (cardS.ge.trans (Nat.card_le_card_of_injective _ l))
  rw [cardS] at t
  omega

theorem alt_outer : Nat.card (OuterAut A) = 2 := by
  have l : Function.Injective (MulAut.conjNormal (H := A)) := by
    apply (injective_iff_map_eq_one _).mpr
    intro g h
    have p (x : A) : g*x.val=x.val*g := by
      have e := congrArg Subtype.val (DFunLike.congr_fun h x)
      exact mul_inv_eq_iff_eq_mul.mp e
    refine faithful (fun x hx => ?_) (p ⟨_,cA⟩)
    obtain ⟨a,rfl⟩ := alt.lift hx
    exact p a
  have t := alt.outer_size (cardS.ge.trans (Nat.card_le_card_of_injective _ l))
  rw [cardA] at t
  omega

end CatLib.FourLetters