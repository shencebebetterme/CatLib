/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:54:09 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.PrimePair
public import CatLib.GroupTheory.ScalarRestriction
public import CatLib.GroupTheory.RootableUnits

/-! # The restriction in the proof of Nikshych–Riepel Lemma 10.2 -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeProduct.Frame
open TwistedGradedVec.TwoFactors ScalarCocycle
open scoped Classical IsMulCommutative
set_option backward.isDefEq.respectTransparency false
variable {p q : ℕ} [hq : Fact q.Prime] {G : Type} [Group G] (D : Frame p q G)
local notation "Γ" => G × Gᵐᵒᵖ
local notation "T" => Multiplicative (ZMod q) × Multiplicative (ZMod q)

/-- The subgroup using (y, op y⁻¹), with the same slope in both factors. -/
abbrev printed := graph D.projection D.projection

def pair : (T) →* D.printed :=
  MonoidHom.mk' (fun x => ⟨(D.r x.1.toAdd,MulOpposite.op (D.r x.2.toAdd)⁻¹), by
    change D.projection (D.r _) = D.projection (D.r _)⁻¹⁻¹
    rw [inv_inv,D.projection_r,D.projection_r]⟩) (by
    intro x y
    apply Subtype.ext
    apply Prod.ext
    · exact D.add _ _
    exact congrArg MulOpposite.op
      ((congrArg Inv.inv (D.add x.2.toAdd y.2.toAdd)).trans (mul_inv_rev _ _)))

def diagonal (y : D.K) : D.printed :=
  ⟨(y,MulOpposite.op y.val⁻¹),show D.projection y = D.projection y.val⁻¹⁻¹ by rw [inv_inv]⟩

theorem pair_injective : Function.Injective D.pair := by
  intro x y h
  have h1 : D.r x.1.toAdd = D.r y.1.toAdd :=
    congrArg (fun u : D.printed => u.val.1) h
  have h2 : (D.r x.2.toAdd)⁻¹ = (D.r y.2.toAdd)⁻¹ :=
    congrArg (fun u : D.printed => u.val.2.unop) h
  exact Prod.ext (Multiplicative.toAdd.injective (D.inj h1))
    (Multiplicative.toAdd.injective (D.inj (inv_injective h2)))

theorem decompose (z : D.printed) : ∃ x : T, ∃ u : D.K, D.pair x * D.diagonal u = z := by
  let a := z.val.1
  let b := z.val.2.unop⁻¹
  have eq : D.tail a = D.tail b := z.property
  refine ⟨(Multiplicative.ofAdd (D.shift a),Multiplicative.ofAdd (D.shift b)),D.tail a,
    Subtype.ext (Prod.ext (D.write a) (MulOpposite.unop_injective ?_))⟩
  change (D.tail a).val⁻¹ * (D.r (D.shift b))⁻¹ = z.val.2.unop
  rw [eq,← mul_inv_rev,D.write]
  exact inv_inv _

theorem power (y : D.K) (x : T) :
    MulAut.conj (D.diagonal y) (D.pair x) = D.pair (x^(D.scale y).val.val) := by
  have e (u : Multiplicative (ZMod q)) :
      y.val * D.r u.toAdd * y.val⁻¹ = D.r (u^(D.scale y).val.val).toAdd := by
    rw [D.conj,toAdd_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]
  apply Subtype.ext
  apply Prod.ext
  · exact e x.1
  apply MulOpposite.unop_injective
  change (y.val⁻¹)⁻¹ * ((D.r x.2.toAdd)⁻¹ * y.val⁻¹) =
    (D.r (x.2 ^ (D.scale y).val.val).toAdd)⁻¹
  rw [← e,mul_inv_rev,mul_inv_rev]

variable [hp : Fact p.Prime]
theorem generated {y : D.K} (ne : y ≠ 1) :
    D.pair.range ⊔ Subgroup.zpowers (D.diagonal y) = ⊤ := by
  let d : D.K →* D.printed := MonoidHom.mk' D.diagonal fun x u =>
    Subtype.ext (Prod.ext rfl (congrArg MulOpposite.op (mul_inv_rev x.val u.val)))
  apply top_unique
  intro z _
  obtain ⟨x,u,rfl⟩ := D.decompose z
  obtain ⟨i,e⟩ := mem_powers_of_prime_card D.ck ne (g' := u)
  change y ^ i = u at e
  subst u
  change D.pair x * d (y ^ i) ∈ D.pair.range ⊔ Subgroup.zpowers (d y)
  rw [map_pow]
  exact Subgroup.mul_mem_sup ⟨x,rfl⟩ ((Subgroup.zpowers (d y)).pow_mem (Subgroup.mem_zpowers _) _)

theorem scale_ne (odd : Odd p) {y : D.K} (ne : y ≠ 1) : (D.scale y).val ^ 2 ≠ 1 := by
  intro e
  have a : y ^ 2 = 1 := D.faithful (by
    rw [map_pow,map_one]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact e)
  have b : y ^ p = 1 := (congrArg (y ^ ·) D.ck.symm).trans (pow_card_eq_one' (x := y))
  exact ne (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes odd.coprime_two_right
    (orderOf_dvd_of_pow_eq_one b) (orderOf_dvd_of_pow_eq_one a)))

variable {k : Type} [Field k] [IsAlgClosed k]

theorem restriction_zero (odd : Odd p) (j : scalarCocycles D.printed kˣ) :
    classes (T) kˣ (along D.pair j) = 1 := by
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨y,h⟩ := D.nontrivial_scale
  have ne : y ≠ 1 := by rintro rfl; exact h (map_one _)
  refine along_power D.pair hq.out ?_ (D.diagonal y) (D.scale y).val.val (D.power y)
    (by rw [ZMod.natCast_zmod_val]; exact D.scale_ne odd ne) j
  have a (x : Multiplicative (ZMod q)) : x ^ q = 1 :=
    (congrArg (x ^ ·) (Nat.card_zmod q).symm).trans (pow_card_eq_one' (x := x))
  exact fun x => Prod.ext (a x.1) (a x.2)

variable (k) [CharZero k]

/-- The target contains a nontrivial class, while every restriction vanishes. -/
theorem not_surjective (odd : Odd p) :
    ∃ c : ScalarH2 (T) kˣ, ∀ j : scalarCocycles D.printed kˣ,
      classes (T) kˣ (along D.pair j) ≠ c := by
  obtain ⟨χ,inj⟩ := Affine.character k q
  let j : scalarCocycles (T) kˣ :=
    ⟨fun x y => (χ (x.1.toAdd * y.2.toAdd)).toMul,by
      intro x y z
      apply congrArg Additive.toMul
      change χ ((x.1.toAdd + y.1.toAdd)*z.2.toAdd) + χ (x.1.toAdd*y.2.toAdd) =
        χ (y.1.toAdd*z.2.toAdd) + χ (x.1.toAdd*(y.2.toAdd+z.2.toAdd))
      rw [add_mul,mul_add,map_add,map_add]
      abel⟩
  refine ⟨classes _ _ j,fun l h => ?_⟩
  obtain ⟨s,e⟩ := (classes_one_iff j).mp (h.symm.trans (D.restriction_zero odd l))
  let x : T := (Multiplicative.ofAdd 1,1)
  let y : T := (1,Multiplicative.ofAdd 1)
  have t : j.val x y = j.val y x := mul_right_cancel
    ((e x y).trans ((mul_comm (s x) (s y)).trans (by rw [← e y x,mul_comm y x])))
  have u : χ (1 * 1) = χ (0 * 0) := congrArg Additive.ofMul t
  exact (one_ne_zero : (1 : ZMod q) ≠ 0) (by simpa using inj u)

end CatLib.PrimeProduct.Frame