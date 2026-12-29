/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:37:13 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Cocycles
public import CatLib.FusionCategory.Pointed.Braided.PrimeReduction
public import CatLib.GroupTheory.GeneralizedDihedral
import Mathlib.GroupTheory.FixedPointFree

/-! # The three isometric actions giving the dihedral fusion rule of order ten

The exponents of the quadratic forms on the cyclic group of order five
are taken modulo ten. The zero form gives the symmetric model. The
remaining two representatives coincide with the two pointed modular
labels. A free action of the involution must act by inversion in any basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepD10
open LowRankPointed GeneralizedDihedral PointedBraiding AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

abbrev Five := Cyclic 5

theorem card_two : Nat.card Two = 2 := Shape.cyclicTwo.card
theorem card_five : Nat.card Five = 5 := Shape.cyclicFive.card

/-- The exponent at a generator is 0, 2 or 4 modulo 10. -/
def table (t : Fin 3) : Table Five 10 :=
  Cyclic.table (n := 5) (2*t.val,0)

theorem coherent : ∀ t, (table t).Coherent := by decide +kernel

def cocycle (t : Fin 3) : cocycles Five ℂˣ :=
  Cyclic.cocycle (n := 5) (coherent t).form.toQuadraticForm

theorem diagonal (t : Fin 3) (a : Five) :
    (cocycle t).val.2 a a = root ((table t).q a) :=
  Cyclic.cocycle_self (n := 5) (coherent t).form.toQuadraticForm a

/-- The nontrivial cases are exactly the two pre-existing pointed modular models. -/
theorem cocycle_succ (i : Fin 2) :
    cocycle i.succ = Label.cocycle ⟨.cyclicFive,i⟩ := by
  fin_cases i <;> rfl

theorem inversion_free : ∀ (g : Two) (a : Five), a ≠ 1 → inversion Five g a = a → g = 1 := by
  decide +kernel

/-- Lift inversion for each form. Cubing inverts squaring on the group of degrees. -/
def action (t : Fin 3) : IsometricAction Two (cocycle t) where
  onDegrees := inversion Five
  isometry g a := by
    rw [diagonal,diagonal]
    exact congrArg root ((show ∀ (i : Fin 3) (u : Two) (x : Five),
      (table i).q (inversion Five u x) = (table i).q x by decide +kernel) t g a)
  power := ⟨3,by rw [← Nat.card_eq_fintype_card,card_two]; decide +kernel⟩

variable {H : Type*} [CommGroup H] [Finite H]

/-- Every marking intertwines a free involution with inversion. -/
theorem intertwines (ρ : Two →* MulAut H) (free : ∀ g a, a ≠ 1 → ρ g a = a → g = 1)
    (e : Five ≃* H) (g : Two) (a : Five) :
    ρ g (e a) = e (inversion Five g a) := by
  rcases GeneralizedDihedral.cases g with rfl|rfl
  · simp
  have hf : MonoidHom.FixedPointFree (ρ flip) := by
    intro x hx
    exact by_contra fun ne => flip_ne (free flip x ne hx)
  have hi : Function.Involutive (ρ flip) := by
    intro x
    rw [← MulAut.mul_apply,← map_mul,flip_sq,map_one]
    rfl
  rw [hf.coe_eq_inv_of_involutive hi]
  simp [inversion]

private theorem complete : ∀ c : Cyclic.Coordinates 5, (Cyclic.table c).Coherent →
    ∃ (t : Fin 3) (i : Fin 4), (table t).Agrees (Cyclic.table c) (Shape.cyclicFive.move i) := by
  decide +kernel

/-- Include degenerate forms; no nondegeneracy assumption is needed on the quotient. -/
theorem marked_form (Q : PreMetricForm ℂ H) (card : Nat.card H = 5) :
    ∃ t, ∃ e : Five ≃* H, ∀ a, Q.q (e a) = (cocycle t).val.2 a a := by
  obtain ⟨f⟩ := (ModularData.nonempty_mulEquiv_of_card_le_five H).2.2.2 card
  obtain ⟨c,hc⟩ := Cyclic.coordinates (n := 5) Q 1 (by simp) f.symm
  obtain ⟨t,i,hi⟩ := complete c hc.coherent
  refine ⟨t,(Shape.cyclicFive.aut i).trans f.symm,fun a => ?_⟩
  rw [diagonal]
  exact (hc.change (Shape.cyclicFive.aut i) hi).1 a

theorem marks : IsometricAction.MarksFreeActions action := by
  intro A _ _ ρ Q card free _
  obtain ⟨t,e,h⟩ := marked_form Q (card.trans card_five)
  exact ⟨t,e,h,intertwines ρ free e⟩

/-- The set of quadratic values detects the orbit, even without multiplicities. -/
theorem separated (s t : Fin 3)
    (f : ∀ a, ∃ b, (cocycle t).val.2 b b = (cocycle s).val.2 a a)
    (g : ∀ a, ∃ b, (cocycle s).val.2 b b = (cocycle t).val.2 a a) : s = t := by
  have distinct : ∀ i j : Fin 3, (∀ a, ∃ b, (table j).q b = (table i).q a) →
      (∀ a, ∃ b, (table i).q b = (table j).q a) → i = j := by decide +kernel
  apply distinct
  · intro a
    obtain ⟨b,h⟩ := f a
    rw [diagonal,diagonal] at h
    exact ⟨b,root_injective h⟩
  · intro a
    obtain ⟨b,h⟩ := g a
    rw [diagonal,diagonal] at h
    exact ⟨b,root_injective h⟩

end CatLib.RankFour.RepD10
