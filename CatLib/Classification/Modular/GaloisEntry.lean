/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:59:34 +08:00
-/
module

public import CatLib.Classification.Modular.GaloisRank
public import CatLib.NumberTheory.PrimitiveRootCount

/-! # Galois orbits for a single fusion table

When a braided class has two ribbon lifts, an invariant sign separating
the lifts can distinguish two Galois orbits. The cardinality argument
below checks that each orbit maps bijectively to all braided classes.
-/

@[expose] public section
noncomputable section
namespace CatLib

/-- A complete invariant with an independently known class count
identifies the quotient with the full parameter set. -/
def classesEquivOfCard {X I : Type*} {s : Setoid X} (f : X → I)
    (h : ∀ x y, s.r x y ↔ f x = f y)
    (card : Nat.card (Quotient s) = Nat.card I) (pos : 0 < Nat.card I) :
    Quotient s ≃ I := by
  let g : Quotient s → I := Quotient.lift f (fun x y a => (h x y).mp a)
  let := Nat.finite_of_card_ne_zero pos.ne'
  refine Equiv.ofBijective g ((Nat.bijective_iff_injective_and_card g).mpr ⟨?_,card⟩)
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ x y => exact fun z => Quotient.sound ((h x y).mpr z)

namespace LowRankModular
open CategoryTheory FusionTable RibbonRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Orbit sizes for both quotients of the modular realizations of a table.
The first forgets the ribbon, the second remembers it. -/
def EntryOrbits (a : Entry) (b r : Multiset ℕ) : Prop :=
  OrbitSizes (BraidedOrbit.{1,0} a.laws) b ∧ OrbitSizes (RibbonOrbit.{1,0} a.laws) r

namespace EntryOrbits
variable {a : Entry} {b r : ℕ}

theorem single (counts : entryCounts a = (b,r)) (hb : 0 < b) (hr : 0 < r)
    (all : ∀ P Q : Modular.{1,0} a.laws,
      ∃ σ, P.val.ribbon.EquivalentOver ℂ (Q.conjugate σ).val.ribbon) :
    EntryOrbits a {b} {r} := by
  constructor
  · refine OrbitSizes.single ?_ (congrArg Prod.fst counts) hb
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ P Q =>
      obtain ⟨σ,E,_⟩ := all P Q
      exact (braidedOrbit_mk P Q).mpr ⟨σ,⟨E⟩⟩
  · refine OrbitSizes.single ?_ (congrArg Prod.snd counts) hr
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ P Q => exact (ribbonOrbit_mk P Q).mpr (all P Q)

/-- The sign is constant on conjugacy classes, separates the lifts of
each braided class and completely detects conjugacy. -/
theorem of_sign (counts : entryCounts a = (b,2*b)) (hb : 0 < b)
    (sign : Modular.{1,0} a.laws → ℂ) (sq : ∀ P, sign P ^ 2 = 1)
    (lift : ∀ P Q, P.val.ribbon.EquivalentOver ℂ Q.val.ribbon ↔
      Nonempty (LinearBraidedEquivalence ℂ P.val.C Q.val.C) ∧ sign P = sign Q)
    (orbit : ∀ P Q,
      (∃ σ, P.val.ribbon.EquivalentOver ℂ (Q.conjugate σ).val.ribbon) ↔ sign P = sign Q) :
    EntryOrbits a {b} {b,b} := by
  let B := Quotient (underlyingBraidedSetoid.{1,0} a.laws)
  let S := {z : ℂ // z ^ 2 = 1}
  have cB : Nat.card B = b := congrArg Prod.fst counts
  have cS : Nat.card S = 2 := Complex.natCard_pow_eq 2 one_ne_zero
  have c : Nat.card (S × B) = 2 * b := by rw [Nat.card_prod,cS,cB]
  let f (P : Modular.{1,0} a.laws) : S × B := (⟨sign P,sq P⟩,Quotient.mk _ P)
  let e := classesEquivOfCard (s := modularSetoid a.laws) f
    (fun P Q => (lift P Q).trans (by
      rw [Prod.ext_iff,and_comm]
      exact and_congr (Subtype.ext_iff (a1 := (f P).1) (a2 := (f Q).1)).symm
        (Quotient.eq (r := underlyingBraidedSetoid a.laws) (x := P) (y := Q)).symm))
    ((congrArg Prod.snd counts).trans c.symm) (by rw [c]; omega)
  have o (x y) : RibbonOrbit a.laws x y ↔ (e x).1 = (e y).1 := by
    induction x, y using Quotient.inductionOn₂ with
    | _ P Q => exact (ribbonOrbit_mk P Q).trans ((orbit P Q).trans (Subtype.ext_iff (a1 := (f P).1) (a2 := (f Q).1)).symm)
  constructor
  · refine OrbitSizes.single ?_ cB hb
    intro x y
    let u : S := ⟨1,one_pow 2⟩
    obtain ⟨P,hP⟩ := Quotient.exists_rep (e.symm (u,x))
    obtain ⟨Q,hQ⟩ := Quotient.exists_rep (e.symm (u,y))
    have p := e.eq_symm_apply.mp hP
    have q := e.eq_symm_apply.mp hQ
    have px : Quotient.mk (underlyingBraidedSetoid a.laws) P = x := congrArg Prod.snd p
    have qy : Quotient.mk (underlyingBraidedSetoid a.laws) Q = y := congrArg Prod.snd q
    rw [← px,← qy,braidedOrbit_mk]
    obtain ⟨σ,E,_⟩ := (ribbonOrbit_mk P Q).mp ((o _ _).mpr
      ((congrArg Prod.fst p).trans (congrArg Prod.fst q).symm))
    exact ⟨σ,⟨E⟩⟩
  · let := Nat.finite_of_card_ne_zero (cS.trans_ne (by decide : 2 ≠ 0))
    let := Nat.finite_of_card_ne_zero (cB.trans_ne hb.ne')
    let := Fintype.ofFinite S
    let := Fintype.ofFinite B
    let j := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans cS)
    let k := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans cB)
    refine ⟨Fin 2,inferInstance,fun _ => b,
      (e.trans (Equiv.prodCongr j k)).trans (Equiv.sigmaEquivProd _ _).symm,
      fun _ => hb,fun x y => (o x y).trans j.injective.eq_iff.symm,?_⟩
    rw [Fin.sum_univ_two]
    rfl

end EntryOrbits
end LowRankModular
end CatLib
