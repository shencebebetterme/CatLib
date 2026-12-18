/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:41:40 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.Sign
public import CatLib.Models.TambaraYamagami.Lens.OddComponent

/-! # Reconstruction from the lens-space sequence -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Lens
open Bicharacter
open scoped Classical ComplexConjugate
attribute [local instance] Bicharacter.refinementCount
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ) (τ σ : ℂ)
    [IsParameterPair χ τ] [IsParameterPair ψ σ]
local notation "N" => (Fintype.card A : ℂ)

private theorem torsion_two_one (X : Type*) [AddCommGroup X] [Fintype X] (e : Fintype.card X = 1) :
      torsion X 2 = 1 := Nat.le_antisymm
    ((Fintype.card_le_of_injective (fun a : killed X 2 => a.val) Subtype.val_injective).trans_eq e)
    (torsion_pos _)

namespace Agree
variable {χ ψ τ σ} (h : Agree χ ψ τ σ)
include h

theorem sign_of_card_one (eq : Fintype.card A = 1) : τ = σ := by
  have t := h.two
  rw [torsion_two_one A eq,torsion_two_one B (h.card.symm.trans eq),eq,Nat.cast_one,one_mul,sub_self,eq_comm,sub_eq_zero] at t
  exact t.symm

theorem sign_of_odd_divisor {p : ℕ} (hp : p.Prime) (odd : Odd p) (dv : p ∣ Fintype.card A) :
    τ = σ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,e⟩ := exists_prime_addOrderOf_dvd_card p dv
  have u : a ∈ killed A p := by
    change p • a = 0
    rw [← e,addOrderOf_nsmul_eq_zero]
  apply h.sign_of_odd_torsion odd
  apply Fintype.one_lt_card_iff_nontrivial.mpr
  refine ⟨⟨⟨a,u⟩,0,fun z => hp.ne_one ?_⟩⟩
  exact e.symm.trans (AddMonoid.addOrderOf_eq_one_iff.mpr (congrArg Subtype.val z))

/-- The only unresolved sign case from Theorem 0.1(a) has order 4ᵏ with k positive. -/
theorem exceptional (ne : τ ≠ σ) : ∃ k : ℕ, 0 < k ∧ Fintype.card A = 4^k := by
  obtain ⟨r,d,hd,size⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Fintype.card_ne_zero (α := A)) 2
    (by decide)
  have one : d = 1 := by
    by_contra w
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd w
    exact ne (h.sign_of_odd_divisor hp (hp.odd_of_ne_two (by rintro rfl; exact hd pd))
      (pd.trans (size.symm ▸ Nat.dvd_mul_left d (2^r))))
  rw [one,mul_one] at size
  have rn : r ≠ 0 := by
    rintro rfl
    exact ne (h.sign_of_card_one (by simpa using size))
  have z : ((torsion A 2 : ℂ) - torsion B 2)^2 = 2^(r+2) := by
    have a : (N) * τ ^ 2 = 1 := IsParameterPair.card_mul_sq (χ := χ)
    rw [h.two,h.opposite ne,pow_add,← Nat.cast_ofNat (R := ℂ) (n := 2),← Nat.cast_pow,← size]
    linear_combination 4 * (N) * a
  have w : ((torsion A 2 : ℤ) - torsion B 2)^2 = 2^(r+2) := by exact_mod_cast z
  have u := congrArg Int.natAbs w
  rw [Int.natAbs_pow,Int.natAbs_pow,show (2 : ℤ).natAbs = 2 from rfl] at u
  have t := congrArg (fun n : ℕ => n.factorization 2) u
  rw [Nat.factorization_pow_self Nat.prime_two,Nat.factorization_pow,Finsupp.smul_apply,
    smul_eq_mul] at t
  refine ⟨r/2,by omega,?_⟩
  rw [size,show 4=2^2 by decide,← pow_mul,show 2*(r/2)=r by omega]

theorem sign (nonex : ¬∃ k : ℕ, 0 < k ∧ Fintype.card A = 4^k) : τ = σ :=
  Classical.byContradiction fun ne => nonex (h.exceptional ne)

/-- Theorem 0.1(b) in the stronger form for every odd Hall divisor. -/
theorem odd_hall {m d : ℕ} (odd : Odd m) (cop : m.Coprime d) (size : Fintype.card A = m*d) :
    Isometric (Bicharacter.restrict χ (killed A m)) (Bicharacter.restrict ψ (killed B m)) := by
  have t := h.killed_eq odd
  by_cases big : 1 < torsion A m
  · exact component χ ψ τ σ odd cop size (h.card.symm.trans size) t
      fun _ hj => h.spectrum_eq_of_sign (h.sign_of_odd_torsion odd big) hj
  · have : Subsingleton (killed A m) := not_nontrivial_iff_subsingleton.mp
      (mt Fintype.one_lt_card_iff_nontrivial.mpr big)
    have : Subsingleton (killed B m) := not_nontrivial_iff_subsingleton.mp
      (mt Fintype.one_lt_card_iff_nontrivial.mpr (show ¬1 < torsion B m by rwa [← t]))
    let e := AddEquiv.ofBijective (0 : killed A m →+ killed B m)
      ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
    refine ⟨e,fun a b => ?_⟩
    rw [Subsingleton.elim a 0,map_zero]
    simp [Bicharacter.restrict,IsSymmetricBicharacter.map_zero_left (χ := χ),
      IsSymmetricBicharacter.map_zero_left (χ := ψ)]

private def allTorsion (X : Type*) [AddCommGroup X] [Fintype X] {n : ℕ}
    (e : Fintype.card X = n) : killed X n ≃+ X :=
  AddEquiv.ofBijective (killed X n).subtype ⟨Subtype.val_injective,
    fun a => ⟨⟨a,show n • a = 0 by rw [← e]; exact card_nsmul_eq_zero⟩,rfl⟩⟩

/-- Corollary 0.2. -/
theorem odd_order (odd : Odd (Fintype.card A)) : τ = σ ∧ Isometric χ ψ := by
  have u : τ = σ := by
    apply h.sign
    rintro ⟨k,hk,e⟩
    have t := Odd.of_dvd_nat odd (show 2 ∣ Fintype.card A by
      rw [e]; exact dvd_pow (by decide : 2 ∣ 4) hk.ne')
    exact (by decide : ¬Odd 2) t
  obtain ⟨e,he⟩ := h.odd_hall odd (Nat.coprime_one_right _) (mul_one _).symm
  let i := allTorsion A rfl
  let j := allTorsion B h.card.symm
  refine ⟨u,i.symm.trans (e.trans j),fun a b => ?_⟩
  obtain ⟨x,rfl⟩ := i.surjective a
  obtain ⟨y,rfl⟩ := i.surjective b
  simp only [AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  exact he x y

end Agree

end CatLib.TambaraYamagami.Lens
