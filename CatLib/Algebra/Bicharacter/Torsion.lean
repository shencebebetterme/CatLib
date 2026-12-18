/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:34:33 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.Gauss
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Coprime decomposition of torsion subgroups -/

@[expose] public section
noncomputable section
namespace CatLib.Bicharacter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable (A : Type*) [AddCommGroup A] {m d : ℕ}

def join (m d : ℕ) : killed A m × killed A d →+ A where
  toFun x := x.1.val + x.2.val
  map_zero' := zero_add _
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,AddSubgroup.coe_add]; abel

variable (cop : m.Coprime d)
include cop

theorem common_zero (a : A) (p : m • a = 0) (q : d • a = 0) : a = 0 := by
  have e : addOrderOf a ∣ m.gcd d := Nat.dvd_gcd
    (addOrderOf_dvd_of_nsmul_eq_zero p) (addOrderOf_dvd_of_nsmul_eq_zero q)
  rw [cop.gcd_eq_one,Nat.dvd_one,AddMonoid.addOrderOf_eq_one_iff] at e
  exact e

theorem join_injective : Function.Injective (join A m d) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b⟩ e
  change a.val + b.val = 0 at e
  have h : a.val = 0 := common_zero A cop a.val a.property (by
    rw [eq_neg_of_add_eq_zero_left e,smul_neg,show d • b.val = 0 from b.property,neg_zero])
  rw [h,zero_add] at e
  exact Prod.ext (Subtype.ext h) (Subtype.ext e)

theorem join_range (a : A) : a ∈ Set.range (join A m d) ↔ (m*d) • a = 0 := by
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    change (m*d) • (x.val+y.val) = 0
    rw [smul_add,mul_smul m d y.val, show d • y.val = 0 from y.property,smul_zero,
      mul_comm,mul_smul, show m • x.val = 0 from x.property,smul_zero,zero_add]
  · intro h
    have hx : d.gcdA m • (d • a) ∈ killed A m := by
      change m • _ = (0 : A)
      rw [smul_comm,← mul_smul,h,smul_zero]
    have hy : d.gcdB m • (m • a) ∈ killed A d := by
      change d • _ = (0 : A)
      rw [smul_comm,← mul_smul,mul_comm,h,smul_zero]
    refine ⟨(⟨_,hx⟩,⟨_,hy⟩),?_⟩
    change d.gcdA m • (d • a) + d.gcdB m • (m • a) = a
    have z := congrArg (fun i : ℤ => i • a) (Nat.gcd_eq_gcd_ab d m)
    rw [cop.symm.gcd_eq_one,Nat.cast_one,one_smul,add_smul,mul_smul,mul_smul,
      natCast_zsmul,natCast_zsmul,smul_comm d,smul_comm m] at z
    exact z.symm

variable [Fintype A]

theorem torsion_mul : torsion A (m*d) = torsion A m * torsion A d := by
  let f : killed A m × killed A d → killed A (m*d) := fun x =>
    ⟨join A m d x,(join_range A cop _).mp ⟨x,rfl⟩⟩
  have p : Function.Bijective f := by
    refine ⟨fun _ _ e => join_injective A cop (congrArg Subtype.val e),fun a => ?_⟩
    obtain ⟨x,hx⟩ := (join_range A cop a.val).mpr a.property
    exact ⟨x,Subtype.ext hx⟩
  exact (Fintype.card_congr (Equiv.ofBijective f p)).symm.trans (Fintype.card_prod _ _)

def torsionSplit (cop : m.Coprime d) (e : Fintype.card A = m*d) :
    killed A m × killed A d ≃+ A :=
  AddEquiv.ofBijective (join A m d) ⟨join_injective A cop, fun a =>
    (join_range A cop a).mpr (by rw [← e]; exact card_nsmul_eq_zero)⟩

omit cop in
theorem odd_torsion (odd : Odd m) : Odd (torsion A m) := by
  by_contra h
  have dv : 2 ∣ Fintype.card (killed A m) := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card 2 dv
  have k : m • x = 0 := Subtype.ext x.property
  have p := addOrderOf_dvd_of_nsmul_eq_zero k
  rw [hx] at p
  exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr p)) odd

end CatLib.Bicharacter
