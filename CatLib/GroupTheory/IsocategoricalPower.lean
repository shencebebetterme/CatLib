/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:33:53 +08:00
-/
module

public import CatLib.GroupTheory.IsocategoricalGroup
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Passing an alternating pairing to the 2-primary part

Let n be the odd part of the order of A. The image B of the nth power
map p is a 2-group. The pairing descends by the composite p R p*.
-/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]
namespace Datum
variable (D : Datum G)
local notation "W" => D.A →* ℂˣ
local notation "K" => G ⧸ D.A

variable (n : ℕ)
def image : Subgroup G := (D.A.subtype.comp (powMonoidHom n)).range
local notation "B" => D.image n

def power : D.A →* (B) := (D.A.subtype.comp (powMonoidHom n)).rangeRestrict

theorem power_surj : Function.Surjective (D.power n) :=
  MonoidHom.rangeRestrict_surjective _

theorem power_val (a : D.A) : (D.power n a).val = a.val ^ n :=
  Subgroup.coe_pow _ _ _

theorem image_le : (B) ≤ D.A := by
  rintro _ ⟨a,rfl⟩
  exact (a ^ n).property

instance : (B).Normal where
  conj_mem x hx g := by
    obtain ⟨a,e⟩ := D.power_surj n ⟨x,hx⟩
    refine ⟨MulAut.conjNormal g a,?_⟩
    change (D.power n (MulAut.conjNormal g a)).val = _
    rw [power_val]
    have t := congrArg Subtype.val e
    rw [power_val] at t
    change a.val ^ n = x at t
    exact (map_pow (MulAut.conj g) a.val n).symm.trans (congrArg (MulAut.conj g) t)

instance : IsMulCommutative (B) := by
  refine ⟨⟨fun a b => ?_⟩⟩
  obtain ⟨x,rfl⟩ := D.power_surj n a
  obtain ⟨y,rfl⟩ := D.power_surj n b
  rw [← map_mul,← map_mul,mul_comm]

instance : CommGroup (B) := { (inferInstance : Group (B)) with mul_comm := mul_comm' }

variable [Finite G]

omit [Finite G] in
theorem two_group {r : ℕ} (e : Nat.card D.A = 2^r * n) : IsPGroup 2 (B) := by
  intro x
  obtain ⟨a,rfl⟩ := D.power_surj n x
  refine ⟨r, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow,power_val,← pow_mul,mul_comm,← e,← Subgroup.coe_pow,
    pow_card_eq_one',Subgroup.coe_one,Subgroup.coe_one]

local notation "P" => D.power n
local notation "X" => (B) →* ℂˣ

variable (odd : Odd n) (hp : IsPGroup 2 (D.image n))
omit [Finite G] in
include odd hp in
theorem descended_injective :
    Function.Injective (fun χ : X => P (D.R (χ.comp (P)))) := by
  have cop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr odd
  intro χ ψ eq
  have t : (χ.comp (P)) ^ n = (ψ.comp (P)) ^ n := by
    apply D.R.injective
    refine (map_pow D.R (χ.comp (P)) n).trans (Eq.trans ?_ (map_pow D.R (ψ.comp (P)) n).symm)
    apply Subtype.ext
    exact congrArg (fun x : B => x.val) eq
  apply MonoidHom.ext
  intro a
  obtain ⟨b,rfl⟩ := (hp.powEquiv cop).surjective a
  obtain ⟨c,rfl⟩ := D.power_surj n b
  rw [IsPGroup.powEquiv_apply,map_pow,map_pow]
  exact DFunLike.congr_fun t c

def descended (odd : Odd n) (hp : IsPGroup 2 (D.image n)) : (X) ≃* (B) :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun χ : X => P (D.R (χ.comp (P)))) (fun χ ψ => by
      change P (D.R (χ.comp (P) * ψ.comp (P))) = _
      rw [map_mul,map_mul]))
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨D.descended_injective n odd hp,
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity ..⟩)

omit [Finite G] in
theorem power_conj (x : G) (a : D.A) :
    P (MulAut.conjNormal x a) = MulAut.conjNormal x (P a) := by
  apply Subtype.ext
  rw [power_val]
  change (MulAut.conj x a.val)^n = MulAut.conj x (P a).val
  rw [power_val, map_pow]

omit [Finite G] in
theorem power_act (x : G) (χ : X) :
    D.act (D.q x) (χ.comp (P)) = (χ.comp (MulAut.conjNormal x).symm.toMonoidHom).comp (P) := by
  apply MonoidHom.ext
  intro a
  obtain ⟨c,rfl⟩ := (D.action (D.q x)).surjective a
  rw [act_apply]
  change χ (P c) = χ ((MulAut.conjNormal x).symm (P (MulAut.conjNormal x c)))
  rw [power_conj,MulEquiv.symm_apply_apply]

def reduced (odd : Odd n) (hp : IsPGroup 2 (D.image n)) : Datum G where
  A := B
  R := D.descended n odd hp
  diag χ := D.diag (χ.comp (P))
  invariant x a c := by
    let r := D.descended n odd hp
    obtain ⟨χ,rfl⟩ := r.surjective a
    have eq : r (χ.comp (MulAut.conjNormal x).symm.toMonoidHom) = MulAut.conjNormal x (r χ) := by
      change P (D.R ((χ.comp (MulAut.conjNormal x).symm.toMonoidHom).comp (P))) = _
      rw [← power_act,act_R]
      exact D.power_conj n x _
    change r.symm (MulAut.conjNormal x (r χ)) _ = r.symm (r χ) _
    rw [← eq,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
    exact congrArg χ ((MulAut.conjNormal x).symm_apply_apply c)

end Datum
end CatLib.Isocategorical
