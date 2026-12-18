/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:52:44 +08:00
-/
module

public import CatLib.GroupTheory.CubicMultiplier.Transfer
public import CatLib.GroupTheory.PSL2Nonsplit
public import CatLib.GroupTheory.PSL2Split
public import CatLib.Modular.CongruenceDescent
public import Mathlib.Tactic.NoncommRing

/-! # Cyclic Sylow subgroups at three for prime power levels -/

@[expose] public section
noncomputable section
namespace CatLib.CubicMultiplier
open Subgroup Matrix CongruenceProjection
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

universe u

abbrev reduce {n m : ℕ} (d : m ∣ n) :=
  SpecialLinearGroup.map (n := Fin 2) (ZMod.castHom d (ZMod m))

theorem reduce_surjective {n m : ℕ} [NeZero m] (d : m ∣ n) :
    Function.Surjective (reduce d) := by
  intro x
  obtain ⟨g, rfl⟩ := reduction_surjective m x
  refine ⟨reduction n g, ?_⟩
  apply Subtype.ext
  simp only [reduce,reduction,SpecialLinearGroup.map_apply_coe]
  ext i j
  simp

open PSL2Prime in
theorem field_torus (F : Type) [Field F] [Finite F] (h : ¬ 3 ∣ Nat.card F) :
    ∃ H : Subgroup SL(2,F), IsCyclic H ∧ ¬ 3 ∣ H.index := by
  by_cases d : 3 ∣ Nat.card F + 1
  · obtain ⟨g,hg⟩ := nonsplit_order F
    let H := zpowers g
    refine ⟨H, inferInstance, fun e =>
      nonsplit_coprime (Nat.card_pos (α := F)) Nat.prime_three (by decide) d (e.trans ?_)⟩
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.succ_pos (Nat.card F))
    rw [mul_right_comm (Nat.card F), ← card_sl_two, ← H.index_mul_card]
    exact mul_dvd_mul_left _ ((Nat.card_zpowers g).symm ▸ hg)
  have e : Nat.card (diagonalHom F).range = Nat.card F - 1 :=
    (Nat.card_congr (MonoidHom.ofInjective diagonalHom_injective).toEquiv).symm.trans
      (Nat.card_units F)
  have hi := (diagonalHom F).range.index_mul_card
  rw [card_sl_two, e] at hi
  have he := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt
    (Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial F))) hi
  exact ⟨_, isCyclic_of_surjective _ (diagonalHom F).rangeRestrict_surjective,
    by rw [he, Nat.prime_three.dvd_mul]; exact not_or.mpr ⟨h,d⟩⟩

variable {p n : ℕ} [hp : Fact p.Prime]

/-- The congruence kernel modulo p has no 3-torsion when p differs from three. -/
theorem reduce_trivial (hn : 0 < n) (cop : ¬ 3 ∣ p) (d : p ∣ p^n)
    (g : SL(2,ZMod (p^n))) (hg : reduce d g = 1) (k : ℕ) (pow : g ^ 3 ^ k = 1) :
    g = 1 := by
  induction k generalizing g with
  | zero => simpa using pow
  | succ k ih =>
    rw [pow_succ', pow_mul] at pow
    have cub := ih (g^3) (by rw [map_pow,hg,one_pow]) pow
    let f := ZMod.castHom d (ZMod p)
    let X : Matrix (Fin 2) (Fin 2) (ZMod (p^n)) := g.val
    have e : f.mapMatrix X = 1 := by
      rw [← SpecialLinearGroup.map_apply_coe f g, show SpecialLinearGroup.map f g = 1 from hg]
      rfl
    let Y := X^2 + X + 1
    have hu : IsUnit Y := by
      rw [isUnit_iff_isUnit_det, ← ZMod.natCast_zmod_val Y.det,
        ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hn, ← ZMod.natCast_eq_zero_iff,
        ← map_natCast f, ZMod.natCast_zmod_val, f.map_det]
      have h3 : (3 : ZMod p) ≠ 0 := by
        exact_mod_cast (show (↑(3:ℕ) : ZMod p) ≠ 0 by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact hp.out.coprime_iff_not_dvd.mp (Nat.prime_three.coprime_iff_not_dvd.mpr cop).symm)
      simp only [Y,map_add,map_pow,e,map_one,one_pow]
      rw [show (1 + 1 + 1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = 3 by norm_num,
        det_fin_two]
      simp [show (3 : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1+1+1 by norm_num,
        show (1+1+1 : ZMod p) = 3 by norm_num,h3]
    have ex : X ^ 3 = 1 := by
      change (g.val)^3 = _
      rw [← Matrix.SpecialLinearGroup.coe_pow g,cub]
      rfl
    apply Subtype.ext
    change X = 1
    apply hu.mul_left_cancel
    calc
      Y * X = X ^ 3 + X ^ 2 + X := by unfold Y; noncomm_ring
      _ = Y * 1 := by rw [ex]; unfold Y; noncomm_ring

theorem good_prime_power (hn : 0 < n) (cop : ¬ 3 ∣ p) :
    Good.{u} SL(2,ZMod (p^n)) := by
  obtain ⟨H,hH,hi⟩ := field_torus (ZMod p) (by rwa [Nat.card_zmod])
  have d : p ∣ p^n := dvd_pow_self _ hn.ne'
  let f := reduce d
  let Q := H.comap f
  have hQ : ¬ 3 ∣ Q.index := by
    rwa [show Q.index = H.index from H.index_comap_of_surjective (reduce_surjective d)]
  obtain ⟨P⟩ := Sylow.nonempty (G := Q) (p := 3)
  let g := (f.comp (Q.subtype.comp P.1.subtype)).codRestrict H fun x => x.val.property
  have inj : Function.Injective g := by
    rw [← g.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    obtain ⟨k,hk⟩ := P.2 x
    exact Subtype.ext (Subtype.ext (reduce_trivial hn cop d x.val.val
      (congrArg H.subtype (MonoidHom.mem_ker.mp hx)) k
      (congrArg (Q.subtype.comp P.1.subtype) hk)))
  have : IsCyclic P := isCyclic_of_injective g inj
  have : IsCyclic (P.1.map Q.subtype) :=
    isCyclic_of_surjective _ (Q.subtype.subgroupMap_surjective P.1)
  refine good_of_cyclic _ ?_ (P.2.map Q.subtype)
  rw [index_map_subtype, Nat.prime_three.dvd_mul]
  exact not_or.mpr ⟨P.not_dvd_index,hQ⟩

theorem good_three : Good.{u} SL(2,ZMod 3) := by
  obtain ⟨P⟩ := Sylow.nonempty (G := SL(2,ZMod 3)) (p := 3)
  have d := P.1.card_subgroup_dvd_card
  rw [PSL2Prime.card_sl_two,Nat.card_zmod] at d
  have : IsCyclic P := by
    apply isCyclic_of_card_dvd_prime (p := 3)
    obtain ⟨i,hi⟩ := IsPGroup.iff_card.mp P.2
    rw [hi] at d ⊢
    match i with
    | 0 | 1 => decide
    | i+2 => exact False.elim ((by decide : ¬ 3^2 ∣ 3*(3+1)*(3-1))
        ((pow_dvd_pow 3 (by omega : 2 ≤ i+2)).trans d))
  exact good_of_cyclic P.1 P.not_dvd_index P.2

end CatLib.CubicMultiplier
