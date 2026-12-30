/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:45:21 +08:00
-/
import integrations.gln.TeichmullerPairs
import CatLib.FusionCategory.Frobenius.CyclotomicFrobenius
import CatLib.FusionCategory.Frobenius.PrimeToQuotient

/-! # The cyclotomic exponent on prime-to-p groups -/

noncomputable section
namespace CatLib.Frobenius.Gln.Braids
open External.Companion PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
set_option backward.isDefEq.respectTransparency false

/-- The profinite power relevant to all orders prime to p. -/
def Exponent (m : ProfiniteInt₃) (p : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → ¬p ∣ N → ∃ w : ProfiniteInt₃, lp one m = one ^ p * w ^ N

theorem frobenius_pair {p : ℕ} (hp : p.Prime) :
    ∃ m f, Exponent m p ∧ IsGrothendieckTeichmullerPair m f := by
  obtain ⟨τ,hτ⟩ := cyclotomic_frobenius hp
  obtain ⟨m,f,c,a⟩ := pair_of_automorphism τ
  exact ⟨m,f,fun N h e => c N p h
    (hτ N h e _ (isPrimitiveRoot_circleExp_one_div h).pow_eq_one),a⟩

theorem Exponent.power {p : ℕ} {m : ProfiniteInt₃} (h : Exponent m p) (hp : p.Prime)
    {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P]
    (a : Away p P) (x : P) : lp x m = x^p := by
  by_contra ne
  obtain ⟨H,le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_ne_fun (continuous_const (y := lp x m)) (continuous_const (y := x^p) |>.mul continuous_id))
    (show lp x m ≠ x^p * 1 by rwa [mul_one])
  let n := Nat.card (P ⧸ H.toSubgroup)
  obtain ⟨w,hw⟩ := h n Nat.card_pos (a.order hp H)
  let f : ProfiniteInt₃ →ₜ* P := Hat.lift (zpowersHom P x)
  have e : lp x m = f (lp one m) := (pX1.2 P P (.id _) x x m).2.2.1
  have k : f one = x := K.zp_o_eq_self x
  have u : f w ^ n ∈ H := (QuotientGroup.eq_one_iff _).mp (by
    rw [QuotientGroup.mk_pow]
    exact pow_card_eq_one')
  exact (show lp x m ≠ x^p * f w ^ n from le u)
    (by rw [e,hw,map_mul,map_pow,map_pow,k])

end CatLib.Frobenius.Gln.Braids
