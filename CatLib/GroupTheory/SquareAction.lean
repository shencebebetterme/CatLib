/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:16:59 +08:00
-/
module

public import CatLib.GroupTheory.PrimeSquare
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Transitive actions in which squares stabilize a point -/

@[expose] public section
noncomputable section
namespace CatLib.SquareAction
open MulAction Module
open scoped Classical

abbrev Bits (d : ℕ) := Multiplicative (Fin d → ZMod 2)

theorem elementary {H : Type*} [Group H] (sq1 : ∀ h : H, h^2 = 1)
    {d : ℕ} (card : Nat.card H = 2^d) : Nonempty (H ≃* Bits d) := by
  have inv (h : H) : h⁻¹ = h := inv_eq_of_mul_eq_one_right (by rw [← sq,sq1])
  let : CommGroup H := { ‹Group H› with
    mul_comm := fun a b => by rw [← inv (a*b),mul_inv_rev,inv,inv] }
  let := Nat.finite_of_card_ne_zero (α := H) (card ▸ pow_ne_zero d (by decide))
  let : Module (ZMod 2) (Additive H) := AddCommGroup.zmodModule fun x =>
    show Additive.ofMul (x.toMul ^ 2) = Additive.ofMul 1 from congrArg Additive.ofMul (sq1 _)
  have rank : finrank (ZMod 2) (Additive H) = d := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    have e := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive H)
    rw [Nat.card_zmod] at e
    exact e.symm.trans card
  let b := (Module.finBasis (ZMod 2) (Additive H)).reindex (finCongr rank)
  exact ⟨b.equivFun.toAddEquiv.toMultiplicative⟩

variable {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X]
  {x : X} (fix : ∀ g : G, (g^2) • x = x)
local notation "ρ" => toPermHom G X

include fix

theorem squares (a : (ρ).range) : a^2 = 1 := by
  obtain ⟨_,g,rfl⟩ := a
  apply Subtype.ext
  change (ρ) g ^ 2 = 1
  rw [← map_pow]
  ext y
  obtain ⟨h,rfl⟩ := exists_smul_eq G x y
  change g^2 • h • x = h • x
  have e := congrArg (fun z : X => h • z) (fix (h⁻¹*g*h))
  rw [show (h⁻¹*g*h)^2 = h⁻¹*g^2*h by rw [sq,sq]; group] at e
  simpa only [mul_smul,smul_inv_smul] using e

theorem regular : Function.Bijective (fun a : (ρ).range => a.val x) := by
  constructor
  · intro a b e
    have inv (h : (ρ).range) : h⁻¹ = h :=
      inv_eq_of_mul_eq_one_right (by rw [← sq,squares fix])
    have comm (h l : (ρ).range) : h*l = l*h := by
      rw [← inv (h*l),mul_inv_rev,inv,inv]
    apply Subtype.ext
    ext y
    obtain ⟨g,rfl⟩ := exists_smul_eq G x y
    let l := (ρ).rangeRestrict g
    change (a*l).val x = (b*l).val x
    rw [comm a,comm b]
    exact congrArg l.val e
  intro y
  obtain ⟨g,rfl⟩ := exists_smul_eq G x y
  exact ⟨(ρ).rangeRestrict g,rfl⟩

theorem kernel : (ρ).ker = stabilizer G x := by
  ext g
  rw [MonoidHom.mem_ker,mem_stabilizer_iff]
  constructor
  · intro h
    exact DFunLike.congr_fun h x
  intro h
  exact congrArg Subtype.val (show (ρ).rangeRestrict g = 1 from (regular fix).1 h)

theorem image {d : ℕ} (card : Nat.card X = 2^d) : Nonempty ((ρ).range ≃* Bits d) :=
  elementary (squares fix) ((Nat.card_congr (Equiv.ofBijective _ (regular fix))).trans card)

end CatLib.SquareAction