/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:50:04 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.TwoFactors

/-! # A bitransitive subgroup with distinct stabilizers on the two sides -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.TwoFactors.Klein
open SubgroupDatum Bitransitive
open scoped Classical
set_option backward.isDefEq.respectTransparency false

abbrev Bit := Multiplicative (ZMod 2)
abbrev K := Bit × Bit
abbrev u : Bit := Multiplicative.ofAdd 1
abbrev Γ := K × Kᵐᵒᵖ
local instance : Finite Kᵐᵒᵖ := Finite.of_injective MulOpposite.unop MulOpposite.unop_injective

def subgroup : Subgroup Γ where
  carrier := {x | x.1.2 = x.2.unop.1}
  one_mem' := rfl
  mul_mem' {a b} (ha : a.1.2 = a.2.unop.1) (hb : b.1.2 = b.2.unop.1) := by
    change a.1.2 * b.1.2 = b.2.unop.1 * a.2.unop.1
    rw [ha,hb,mul_comm]
  inv_mem' {a} (ha : a.1.2 = a.2.unop.1) := congrArg Inv.inv ha

variable (k : Type) [Field k]

def sign (a b : Bit) : kˣ := if a = 1 ∨ b = 1 then 1 else -1

theorem either : ∀ a : Bit, a = 1 ∨ a = u := by decide

theorem sign_mul (a b c : Bit) : sign k (a*b) c = sign k a c * sign k b c := by
  rcases either a with rfl | rfl
  · simp [sign]
  rcases either b with rfl | rfl
  · simp [sign]
  rcases either c with rfl | rfl
  · simp [sign]
  simp [sign,show u * u = 1 by decide,show u ≠ 1 by decide]

theorem mul_sign (a b c : Bit) : sign k a (b*c) = sign k a b * sign k a c := by
  have sym (x y : Bit) : sign k x y = sign k y x := by simp [sign,or_comm]
  rw [sym,sign_mul,sym b a,sym c a]

def data : SubgroupDatum (trivialTwist k Γ) where
  H := subgroup
  ψ x y := sign k x.val.1.1 y.val.2.unop.2
  law := by
    intro x y z
    change sign k _ _ * sign k (x.val.1.1 * y.val.1.1) _ =
      1 * (sign k _ _ * sign k _ (z.val.2.unop.2 * y.val.2.unop.2))
    rw [sign_mul,mul_sign,one_mul]
    ac_rfl

theorem full : (left K).range ⊔ subgroup = ⊤ := by
  apply top_unique
  intro z _
  let w : Γ := ((1,z.2.unop.1),z.2)
  refine Subgroup.mem_sup_of_normal_left.mpr ⟨z*w⁻¹,⟨(z*w⁻¹).1,?_⟩,w,rfl,inv_mul_cancel_right _ _⟩
  exact Prod.ext rfl (by change 1 = z.2 * z.2⁻¹; simp)

theorem admissible [CharZero k] :
    Bitransitive.Admissible (data k).H (data k).ψ (left K).range (right K).range := by
  let L := (left K).range
  let R := (right K).range
  have sizes : Nat.card R = Nat.card L :=
    (Nat.card_congr (MonoidHom.ofInjective (right_injective (G := K))).toEquiv).symm.trans
      (Nat.card_congr (MonoidHom.ofInjective (left_injective (G := K))).toEquiv)
  have p : Bitransitive.Admissible (data k).H (data k).ψ R L := by
    apply (Bitransitive.admissible_iff _ R L (fun {_ _} _ _ => mul_comm _ _)
      (data k).ψ (data k).law sizes).mpr
    refine ⟨full,?_⟩
    rintro ⟨_,⟨y,rfl⟩,hy⟩ h
    change (1 : Bit) = y.1⁻¹ at hy
    have t := div_eq_one.mp (h ⟨left K (u,1),⟨(u,1),rfl⟩,rfl⟩)
    change sign k 1 1 = sign k u y.2⁻¹ at t
    have z : y.2⁻¹ = 1 := by
      by_contra ne
      simp [sign,show u ≠ 1 by decide,ne] at t
    apply Subtype.ext
    change right K y = 1
    rw [show y = 1 from Prod.ext (inv_eq_one.mp hy.symm) (inv_eq_one.mp z),map_one]
  exact ⟨p.2.1,p.1,p.2.2.2.1,p.2.2.1,p.2.2.2.2.2,p.2.2.2.2.1⟩

theorem different : left K (u,1) ∈ (data k).H ∧ right K (u,1)⁻¹ ∉ (data k).H := by
  refine ⟨rfl,?_⟩
  change (1 : Bit) ≠ (u⁻¹)⁻¹
  decide

end CatLib.TwistedGradedVec.TwoFactors.Klein
