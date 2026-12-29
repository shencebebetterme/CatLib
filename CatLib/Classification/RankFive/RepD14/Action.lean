/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:48:35 +08:00
-/
module

public import CatLib.Classification.Pointed.DihedralAction

/-! # Inversion on the three quadratic groups of order seven

A quadratic value at a generator has exponent zero, a nonzero square
or a nonsquare modulo seven. We use twice these exponents modulo
fourteen in the common cyclic coordinate system.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepD14
open LowRankPointed GeneralizedDihedral PointedBraiding AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

abbrev Seven := Cyclic 7

theorem card_seven : Nat.card Seven = 7 := Nat.card_zmod 7

def form (t : Fin 3) : Table Seven 14 :=
  Cyclic.table (n := 7) (![0,2,6] t,0)

theorem coherent : ∀ t, (form t).Coherent := by decide +kernel

def cocycle (t : Fin 3) : cocycles Seven ℂˣ :=
  Cyclic.cocycle (n := 7) (coherent t).form.toQuadraticForm

theorem diagonal (t : Fin 3) (a : Seven) :
    (cocycle t).val.2 a a = root ((form t).q a) :=
  Cyclic.cocycle_self (n := 7) (coherent t).form.toQuadraticForm a

def action (t : Fin 3) : IsometricAction Two (cocycle t) :=
  Cyclic.inversionAction (coherent t) ⟨4,by decide +kernel⟩

private def move (i : Fin 6) (x : Seven) : Seven := x ^ (i.val+1)

private theorem move_injective : ∀ i x y, move i x = move i y → x = y := by decide +kernel

private def aut (i : Fin 6) : Seven ≃* Seven :=
  MulEquiv.ofBijective (MonoidHom.mk' (move i) (fun x y => mul_pow x y _))
    (Finite.injective_iff_bijective.mp (fun _ _ => move_injective i _ _))

private theorem complete : ∀ c : Cyclic.Coordinates 7, (Cyclic.table c).Coherent →
    ∃ (t : Fin 3) (i : Fin 6), (form t).Agrees (Cyclic.table c) (move i) := by
  decide +kernel

theorem marked_form {H : Type*} [CommGroup H] [Finite H]
    (Q : PreMetricForm ℂ H) (card : Nat.card H = 7) :
    ∃ t, ∃ e : Seven ≃* H, ∀ a, Q.q (e a) = (cocycle t).val.2 a a := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : IsCyclic H := isCyclic_of_prime_card card
  let f : Seven ≃* H := mulEquivOfCyclicCardEq (card_seven.trans card.symm)
  obtain ⟨c,hc⟩ := Cyclic.coordinates (n := 7) Q 1 (by simp) f
  obtain ⟨t,i,hi⟩ := complete c hc.coherent
  refine ⟨t,(aut i).trans f,fun a => ?_⟩
  rw [diagonal]
  exact (hc.change (aut i) hi).1 a

theorem marks : IsometricAction.MarksFreeActions action :=
  IsometricAction.marks_inversion action (fun _ => rfl)
    (fun Q card => marked_form Q (card.trans card_seven))

theorem separated (s t : Fin 3)
    (f : ∀ a, ∃ b, (cocycle t).val.2 b b = (cocycle s).val.2 a a)
    (g : ∀ a, ∃ b, (cocycle s).val.2 b b = (cocycle t).val.2 a a) : s = t := by
  have distinct : ∀ i j : Fin 3, (∀ a, ∃ b, (form j).q b = (form i).q a) →
      (∀ a, ∃ b, (form i).q b = (form j).q a) → i = j := by decide +kernel
  exact IsometricAction.separated_of_exponents (fun i => (form i).q) diagonal distinct s t f g

end CatLib.RankFive.RepD14
