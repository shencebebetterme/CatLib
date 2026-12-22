/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:43:50 +08:00
-/
module

public import CatLib.GroupTheory.Octahedral.Normal
public import Mathlib.Data.Finite.Perm

/-! # Recovering the symmetric group on four letters from the six-point action -/

@[expose] public section
noncomputable section
namespace CatLib.Octahedral
open MulAction
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {G X : Type*} [Group G] [MulAction G X]

namespace Frame
variable [IsPretransitive G X]
variable {x y u : X} (h : Frame G x y u)
local notation "H" => stabilizer G x
include h

local notation "T" => Sylow 3 G

theorem three (P : T) : Nat.card P = 3 := by
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by rw [h.order]; decide)
  rw [P.card_eq_multiplicity,h.order]
  rw [show 24 = 3*8 from rfl,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
    Nat.Prime.factorization_self (by decide),Nat.factorization_eq_zero_of_not_dvd (by decide)]
  rfl

theorem four : Nat.card (T) = 4 := by
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by rw [h.order]; decide)
  let P : T := Classical.arbitrary _
  have e := P.toSubgroup.card_mul_index
  rw [h.order,h.three P] at e
  have t := P.card_dvd_index
  rw [show P.toSubgroup.index = 8 by omega] at t
  have m := card_sylow_modEq_one 3 G
  have cases : ∀ n : ℕ, n ∣ 8 → n ≡ 1 [MOD 3] → n=1 ∨ n=4 := by
    intro n d q
    have l := Nat.le_of_dvd (by decide : 0 < 8) d
    interval_cases n <;> revert d q <;> decide
  refine (cases _ t m).resolve_left fun c => ?_
  have := (Nat.card_eq_one_iff_unique.mp c).1
  exact h.no_three P.toSubgroup (h.three P)

theorem faithful_sylow : Function.Injective (toPermHom G (T)) := by
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by rw [h.order]; decide)
  let K := (toPermHom G (T)).ker
  let P : T := Classical.arbitrary _
  have sub (Q : T) : K ≤ Subgroup.normalizer (Q : Set G) := by
    intro g hg
    exact Sylow.smul_eq_iff_mem_normalizer.mp
      (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) Q)
  have d := Subgroup.card_dvd_of_le (sub P)
  have e := (Subgroup.normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer,h.four,h.order] at e
  rw [show Nat.card (Subgroup.normalizer (P : Set G)) = 6 by omega] at d
  have n : ¬ 3 ∣ Nat.card K := by
    intro div
    obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 div
    let R := Subgroup.zpowers a.val
    have size : Nat.card R = 3 := by rw [Nat.card_zpowers,Subgroup.orderOf_coe,ha]
    have r : IsPGroup 3 R := IsPGroup.of_card (n := 1) size
    have all (Q : T) : Q.toSubgroup = R := by
      have l : R ≤ Subgroup.normalizer (Q : Set G) :=
        Subgroup.zpowers_le.mpr (sub Q a.property)
      have v : R ≤ Q.toSubgroup := by
        rw [← inf_eq_left,← r.inf_normalizer_sylow Q,inf_eq_left]
        exact l
      exact (Subgroup.eq_of_le_of_card_ge v ((h.three Q).trans size.symm).le).symm
    have : Subsingleton (T) := ⟨fun Q U => Sylow.ext ((all Q).trans (all U).symm)⟩
    exact (by decide : 4 ≠ 1) (h.four.symm.trans Nat.card_unique)
  have c : Nat.card K = 1 := by
    have ne : Nat.card K ≠ 2 := h.no_two K
    have l := Nat.le_of_dvd (by decide : 0 < 6) d
    generalize Nat.card K = b at *
    interval_cases b <;> first | rfl | contradiction
  have := (Nat.card_eq_one_iff_unique.mp c).1
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  exact congrArg Subtype.val (Subsingleton.elim (⟨g,hg⟩ : K) 1)

theorem symmetric : Nonempty (G ≃* Equiv.Perm (Fin 4)) := by
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by rw [h.order]; decide)
  let e : (T) ≃ Fin 4 := Classical.choice (Finite.card_eq.mp (h.four.trans (Nat.card_fin 4).symm))
  have b : Function.Bijective (toPermHom G (T)) := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨h.faithful_sylow,?_⟩
    rw [Nat.card_perm,h.four,h.order]
    rfl
  exact ⟨(MulEquiv.ofBijective _ b).trans (Equiv.permCongrHom e)⟩

end Frame
end CatLib.Octahedral