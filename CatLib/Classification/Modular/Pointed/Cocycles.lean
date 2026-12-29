/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:35:12 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Labels
public import CatLib.GroupTheory.AbelianTraceSurjective
public import CatLib.GroupTheory.ZModCocycle

/-! # Concrete abelian three-cocycles for the low-order tables

The cyclic models use the canonical lift and its carry. In the Klein group
we combine the representatives on the two axes with one extra crossing
given by the polarization. The associators and braidings are therefore
specified even before passing to equivalence classes.
-/

@[expose] public section
noncomputable section

namespace CatLib.LowRankPointed

open Multiplicative AbelianThreeCocycle

variable {A : Type*} [CommGroup A]

namespace Cyclic

variable {n : ℕ} [NeZero n] (q : quadraticForms (Cyclic n) A)

/-- Put the value on a generator into the cyclic carry construction. -/
def cocycle : cocycles (Cyclic n) A :=
  ofZMod n (q.val (gen n))
    (by rw [← quadratic_zpow, zpow_natCast, gen_pow_order, quadratic_one])
    (by rw [zpow_mul, zpow_ofNat, pow_two, ← bilinear_self, ← map_zpow, zpow_natCast,
      gen_pow_order, map_one])

theorem cocycle_self (x : Cyclic n) : (cocycle q).val.2 x x = q.val x := by
  rw [cocycle, ofZMod_crossing, ← quadratic_pow, gen_pow_val]

end Cyclic

namespace Klein

def fst : Klein →* Cyclic 2 := MonoidHom.mk' (fun x => ofAdd x.toAdd.1) (fun _ _ => rfl)
def snd : Klein →* Cyclic 2 := MonoidHom.mk' (fun x => ofAdd x.toAdd.2) (fun _ _ => rfl)
def inl : Cyclic 2 →* Klein := MonoidHom.mk' (fun a => ofAdd (a.toAdd,0)) (by
  intro a b
  apply toAdd.injective
  simp)
def inr : Cyclic 2 →* Klein := MonoidHom.mk' (fun a => ofAdd (0,a.toAdd)) (by
  intro a b
  apply toAdd.injective
  simp)

variable (q : quadraticForms Klein A)

/-- First factor, second factor and the cross term, in a fixed order. -/
def cocycle : cocycles Klein A :=
  combine q (inl.comp fst) (inr.comp snd)
    (pull fst (Cyclic.cocycle (pullForm inl q))) (pull snd (Cyclic.cocycle (pullForm inr q)))

theorem cocycle_self (a : Klein) : (cocycle q).val.2 a a = q.val a := by
  have h : ((inl.comp fst) * (inr.comp snd)) a = a := by
    apply toAdd.injective
    simp [inl, inr, fst, snd]
  exact (combine_diagonal q (inl.comp fst) (inr.comp snd)
    (v := pull fst (Cyclic.cocycle (pullForm inl q)))
    (w := pull snd (Cyclic.cocycle (pullForm inr q)))
    (fun g => Cyclic.cocycle_self (pullForm inl q) (fst g))
    (fun g => Cyclic.cocycle_self (pullForm inr q) (snd g)) a).trans (congrArg q.val h)

end Klein

namespace Shape

def cocycle : (s : Shape) → quadraticForms s.G A → cocycles s.G A
  | cyclicTwo => Cyclic.cocycle (n := 2)
  | cyclicThree => Cyclic.cocycle (n := 3)
  | cyclicFour => Cyclic.cocycle (n := 4)
  | kleinFour => Klein.cocycle
  | cyclicFive => Cyclic.cocycle (n := 5)

theorem cocycle_self (s : Shape) (q : quadraticForms s.G A) (x : s.G) :
    (s.cocycle q).val.2 x x = q.val x := by
  cases s
  · exact Cyclic.cocycle_self (n := 2) q x
  · exact Cyclic.cocycle_self (n := 3) q x
  · exact Cyclic.cocycle_self (n := 4) q x
  · exact Klein.cocycle_self q x
  · exact Cyclic.cocycle_self (n := 5) q x

end Shape

namespace Label

/-- The abelian three-cocycle of a braided label, independent of the ribbon sign. -/
def cocycle (a : Label) : cocycles a.1.G ℂˣ :=
  a.1.cocycle a.form.toQuadraticForm

theorem cocycle_self (a : Label) (x : a.1.G) :
    a.cocycle.val.2 x x = a.form.q x := a.1.cocycle_self _ x

theorem cocycle_metric (a : Label) :
    (Laws.preMetricForm a.cocycle.property).IsMetric := by
  intro g hg
  refine a.metric g fun h => ?_
  have hx := hg h
  change a.cocycle.val.2 (g*h) (g*h) / (a.cocycle.val.2 g g * a.cocycle.val.2 h h) = 1
    at hx
  rw [a.cocycle_self, a.cocycle_self, a.cocycle_self] at hx
  exact hx

end Label
end CatLib.LowRankPointed
