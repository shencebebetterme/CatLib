/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:06:18 +08:00
-/
module

public import CatLib.NumberTheory.CarmichaelBound

/-! # Sizes of orbits of prime-power roots under squared automorphisms -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem square_orbit {z : ℂ} {I : Type*} [Fintype I] (x : I → ℂ)
    (act : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ i, x i = σ (σ z))
    (pos : 0 < orderOf z) [IsCyclic (ZMod (orderOf z))ˣ] :
    (orderOf z).totient ≤ 2 * Fintype.card I := by
  let n := orderOf z
  let : NeZero n := ⟨pos.ne'⟩
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod n)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient] at hu
  have row (a : (ZMod n)ˣ) : ∃ i, x i = z ^ ((a:ZMod n).val ^ 2) := by
    obtain ⟨σ,e⟩ := CyclotomicProjection.power_automorphism pos (ZMod.val_coe_unit_coprime a).symm
    obtain ⟨i,hi⟩ := act σ
    exact ⟨i,by rw [hi,e _ (pow_orderOf_eq_one z),map_pow,e _ (pow_orderOf_eq_one z),
      ← pow_mul,sq]⟩
  choose f hf using row
  have inj : Function.Injective (fun i : Fin (orderOf (u^2)) => f (u^i.val)) := by
    intro i j e
    have eq := (hf (u^i.val)).symm.trans ((congrArg x e).trans (hf (u^j.val)))
    have m := ((isOfFinOrder_iff_pow_eq_one.mpr ⟨_,pos,pow_orderOf_eq_one z⟩).pow_eq_pow_iff_modEq).mp eq
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow] at m
    change (((↑(u^i.val) : ZMod n).val : ZMod n)^2) =
      (((↑(u^j.val) : ZMod n).val : ZMod n)^2) at m
    simp only [ZMod.natCast_zmod_val,Units.val_pow_eq_pow_val] at m
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := u^2) i.isLt j.isLt
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val,← pow_mul,mul_comm 2] using m
  have b := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at b
  have d : orderOf u ∣ 2 * orderOf (u^2) :=
    orderOf_dvd_of_pow_eq_one (by rw [pow_mul,pow_orderOf_eq_one])
  exact (show n.totient ≤ 2 * orderOf (u^2) from hu ▸
    Nat.le_of_dvd (Nat.mul_pos (by decide) (orderOf_pos _)) d).trans (by omega)

theorem prime_orbit {p n : ℕ} (hp : p.Prime) (large : 5 ≤ p)
    {z : ℂ} (ne : z ≠ 1) (hz : z^(p^n) = 1)
    {I : Type*} [Fintype I] (x : I → ℂ)
    (act : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ i, x i = σ (σ z)) (le : Fintype.card I ≤ p) :
    z^p = 1 ∧ p ≤ 2 * Fintype.card I + 1 := by
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hz)
  have pos := Nat.pow_pos hp.pos (n := k)
  have cyc : IsCyclic (ZMod (orderOf z))ˣ := by
    rw [e]
    exact ZMod.isCyclic_units_of_prime_pow p hp (by omega) k
  have b := square_orbit x act (by omega)
  rw [e] at b
  cases k with
  | zero => simp at e; exact (ne e).elim
  | succ k =>
    rw [Nat.totient_prime_pow_succ hp] at b
    cases k with
    | zero =>
      simp only [pow_zero,one_mul] at b
      exact ⟨orderOf_dvd_iff_pow_eq_one.mp (by rw [e,pow_one]),by omega⟩
    | succ k =>
      have a := Nat.le_self_pow (by omega : k+1 ≠ 0) p
      have t := (Nat.mul_le_mul a (by omega : 4 ≤ p-1)).trans b
      omega

end CatLib.Codegree
