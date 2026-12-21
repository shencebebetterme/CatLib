/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:54:26 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.OddTwist
public import CatLib.FusionCategory.Pointed.PreMetricIdentification

/-! # The unique premetric group of order four with one fermion and two bosons -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

open AbelianThreeCocycle PointedBraiding

abbrev Bit := Multiplicative (ZMod 2)
abbrev Klein := Bit × Bit
def mark : Klein := (Multiplicative.ofAdd 1,1)

section
variable {G : Type*} [CommGroup G]

private def bitMap (x : G) (h : x * x = 1) : Bit →* G :=
  MonoidHom.mk' (fun b => if b = 1 then 1 else x) (by
    intro a b
    have H : ∀ z : Bit, z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
    rcases H a with rfl|rfl <;> rcases H b with rfl|rfl <;>
      simp [show (Multiplicative.ofAdd 1 : Bit) ≠ 1 by decide,
        show (Multiplicative.ofAdd 1 : Bit) * Multiplicative.ofAdd 1 = 1 by decide,h])

theorem klein_form [Finite G] (q : PreMetricForm ℂ G) (card : Nat.card G = 4)
    (f a : G) (ff : f * f = 1) (nf : f ≠ 1) (na : a ≠ 1) (ne : a ≠ f)
    (form : ∀ g, (q.q g : ℂ) = if g = f then -1 else 1) :
    ∃ e : Klein ≃* G, ∀ b, (q.q (e b) : ℂ) = if b = mark then -1 else 1 := by
  let := Fintype.ofFinite G
  have af : a * f ≠ 1 := fun h => ne (mul_right_cancel (h.trans ff.symm))
  have all : ({1,f,a,a*f} : Finset G) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,card]
    simp [nf.symm,na.symm,af.symm,ne.symm,nf,na]
  have aa : a * a = 1 := by
    have mem : a * a ∈ ({1,f,a,a*f} : Finset G) := by rw [all]; simp
    have diff : a * a ≠ f := by
      intro eq
      let Q : quadraticForms G ℂˣ := ⟨q.q,q.inv,q.polar_mul⟩
      have p : q.q (a ^ 2) = q.q a ^ (2*2 : ℕ) := quadratic_pow Q a _
      rw [sq,eq] at p
      have z := congrArg Units.val p
      rw [Units.val_pow_eq_pow_val, form, form,ite_eq_left rfl,ite_eq_right ne] at z
      norm_num at z
    simpa [diff,na,ne] using mem
  let g := (bitMap f ff).coprod (bitMap a aa)
  have on : g mark = f := by simp [g,mark,bitMap,show (Multiplicative.ofAdd 1 : Bit) ≠ 1 by decide]
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_one _).mpr
    rintro ⟨x,y⟩
    have H : ∀ z : Bit, z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
    rcases H x with rfl|rfl <;> rcases H y with rfl|rfl <;>
      simp [g,bitMap,show (Multiplicative.ofAdd 1 : Bit) ≠ 1 by decide,na,nf,
        show f * a ≠ 1 by rw [mul_comm]; exact af]
  have size : Fintype.card Klein = Fintype.card G := by
    rw [Nat.card_eq_fintype_card] at card
    rw [card]
    decide
  refine ⟨MulEquiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,size⟩),fun b => ?_⟩
  change (q.q (g b) : ℂ) = _
  simp [form, ← on, inj.eq_iff]
end
end CatLib.Fermionic
