/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:00:32 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiGauge

/-! # Transporting a gauge equivalence along strict isomorphisms

The twist is stored on the target. A strict change of target coordinates
acts on its two legs. In particular the round trip through the endomorphism
algebra of the forgetful functor still gives a *single* normalized twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra
open scoped TensorProduct
open TensorLeg
set_option backward.isDefEq.respectTransparency false
variable {k A B C : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Ring C] [Algebra k C] {Q : QuasiBialgebra k A} {R : QuasiBialgebra k B}
    {S : QuasiBialgebra k C}

/-- An algebra isomorphism preserving the three structure maps literally. -/
structure StrictIso (Q : QuasiBialgebra k A) (R : QuasiBialgebra k B) where
  e : A ≃ₐ[k] B
  counit : ∀ x, R.counit (e x) = Q.counit x
  delta : ∀ x, Algebra.TensorProduct.congr e e (Q.delta x) = R.delta (e x)
  associator : Algebra.TensorProduct.congr e (Algebra.TensorProduct.congr e e)
    Q.associator.val = R.associator.val

namespace StrictIso

abbrev two (e : A ≃ₐ[k] B) := Algebra.TensorProduct.congr e e
abbrev three (e : A ≃ₐ[k] B) := Algebra.TensorProduct.congr e (two e)

theorem two_trans (e : A ≃ₐ[k] B) (f : B ≃ₐ[k] C) (x : A ⊗[k] A) :
    two (e.trans f) x = two f (two e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]

theorem three_trans (e : A ≃ₐ[k] B) (f : B ≃ₐ[k] C) (x : A ⊗[k] (A ⊗[k] A)) :
    three (e.trans f) x = three f (three e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    change f (e x) ⊗ₜ[k] two (e.trans f) y = f (e x) ⊗ₜ[k] two f (two e y)
    rw [two_trans]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]

variable (F : Q.StrictIso R)

/-- The inverse strict isomorphism. -/
def symm : R.StrictIso Q where
  e := F.e.symm
  counit y := by simpa using (F.counit (F.e.symm y)).symm
  delta y := by
    change (two F.e).symm (R.delta y) = _
    apply (two F.e).symm_apply_eq.mpr
    simpa using (F.delta (F.e.symm y)).symm
  associator := (three F.e).symm_apply_eq.mpr F.associator.symm

theorem map_counit_left (x : A ⊗[k] A) :
    TensorProduct.lid k B (R.counit.toLinearMap.rTensor B (two F.e x)) =
      F.e (TensorProduct.lid k A (Q.counit.toLinearMap.rTensor A x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change R.counit (F.e a) • F.e b = F.e (Q.counit a • b)
    rw [F.counit,map_smul]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem map_counit_right (x : A ⊗[k] A) :
    TensorProduct.rid k B (R.counit.toLinearMap.lTensor B (two F.e x)) =
      F.e (TensorProduct.rid k A (Q.counit.toLinearMap.lTensor A x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change R.counit (F.e b) • F.e a = F.e (Q.counit b • a)
    rw [F.counit,map_smul]
  | add x y hx hy => simp only [map_add,hx,hy]

/-- Transport both legs of a normalized twist. -/
def mapTwist (t : Q.Twist) : R.Twist where
  J := Units.map (two F.e).toMonoidHom t.J
  counit_left := (F.map_counit_left t.J.val).trans (by rw [t.counit_left,map_one])
  counit_right := (F.map_counit_right t.J.val).trans (by rw [t.counit_right,map_one])

theorem map_twistedDelta (t : Q.Twist) (a : A) :
    two F.e (t.twistedDelta a) = (F.mapTwist t).twistedDelta (F.e a) := by
  change two F.e ((t.J⁻¹).val * Q.delta a * t.J.val) =
    two F.e (t.J⁻¹).val * R.delta (F.e a) * two F.e t.J.val
  rw [map_mul,map_mul,← F.delta]

theorem map_firstTwo (x : A ⊗[k] A) :
    three F.e (firstTwo x) = firstTwo (two F.e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change F.e a ⊗ₜ[k] (F.e b ⊗ₜ[k] F.e 1) = F.e a ⊗ₜ[k] (F.e b ⊗ₜ[k] 1)
    rw [map_one]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem map_lastTwo (x : A ⊗[k] A) :
    three F.e (lastTwo x) = lastTwo (two F.e x) := by
  change F.e 1 ⊗ₜ[k] two F.e x = 1 ⊗ₜ[k] two F.e x
  rw [map_one]

theorem map_deltaLast (x : A ⊗[k] A) :
    three F.e (deltaLast Q.delta x) = deltaLast R.delta (two F.e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change F.e a ⊗ₜ[k] two F.e (Q.delta b) = F.e a ⊗ₜ[k] R.delta (F.e b)
    exact congrArg (F.e a ⊗ₜ[k] ·) (F.delta b)
  | add x y hx hy => simp only [map_add,hx,hy]

theorem map_deltaFirst (x : A ⊗[k] A) :
    three F.e (TensorLeg.deltaFirst Q.delta x) = TensorLeg.deltaFirst R.delta (two F.e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change three F.e (TensorProduct.assoc k A A A (Q.delta a ⊗ₜ[k] b)) =
      TensorProduct.assoc k B B B (R.delta (F.e a) ⊗ₜ[k] F.e b)
    rw [← F.delta]
    generalize Q.delta a = y
    induction y using TensorProduct.inductionOn with
    | tmul p q => rfl
    | add p q hp hq => simp only [TensorProduct.add_tmul,map_add,hp,hq]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem map_twistedAssociator (t : Q.Twist) :
    three F.e t.twistedAssociator.val = (F.mapTwist t).twistedAssociator.val := by
  change three F.e (lastTwo (t.J⁻¹).val * deltaLast Q.delta (t.J⁻¹).val *
    Q.associator.val * TensorLeg.deltaFirst Q.delta t.J.val * firstTwo t.J.val) = _
  rw [map_mul,map_mul,map_mul,map_mul,F.map_lastTwo,F.map_deltaLast,
    F.map_deltaFirst,F.map_firstTwo]
  have h : three F.e Q.associator.val = R.associator.val := F.associator
  rw [h]
  rfl

end StrictIso
open StrictIso

/-- Change the algebra coordinates on the source of a gauge equivalence. -/
def StrictIso.transGauge (F : Q.StrictIso R) (G : R.GaugeEquiv S) : Q.GaugeEquiv S where
  e := F.e.trans G.e
  twist := G.twist
  counit x := (G.counit _).trans (F.counit x)
  delta x := (two_trans F.e G.e _).trans ((congrArg (two G.e) (F.delta x)).trans (G.delta _))
  associator := (three_trans F.e G.e _).trans
    ((congrArg (three G.e) F.associator).trans G.associator)

/-- Change the target coordinates, transporting the twist as well. -/
def GaugeEquiv.transStrict (F : Q.GaugeEquiv R) (G : R.StrictIso S) : Q.GaugeEquiv S where
  e := F.e.trans G.e
  twist := G.mapTwist F.twist
  counit x := (G.counit _).trans (F.counit x)
  delta x := (two_trans F.e G.e _).trans
    ((congrArg (two G.e) (F.delta x)).trans (G.map_twistedDelta _ _))
  associator := (three_trans F.e G.e _).trans
    ((congrArg (three G.e) F.associator).trans (G.map_twistedAssociator _))

end CatLib.QuasiBialgebra
