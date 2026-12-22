/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:46:30 +08:00
-/
module

public import CatLib.Models.IzumiXu.Inverses
public import CatLib.FusionCategory.FusionMultiplicity.VariableSlots

/-! # Channels for the three invertible lines and the Izumi–Xu generator -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu
open FusionMultiplicity Coeff

abbrev Slot := Fin 3
abbrev ChannelPath := FusionMultiplicity.Path Label Slot

def channels : VariableSlots Label 3 where
  unit := 0
  multiplicity := multiplicity
  bound := by decide +kernel
  left := by decide +kernel
  right := by decide +kernel

abbrev rules := channels.rules

def supportedNum (inv : Bool) (a b c e : Label) (x y : ChannelPath) : R :=
  if rules.leftValid a b c e x ∧ rules.rightValid a b c e y then
    let u := numerator a b c e x.1 x.2.1.val x.2.2.val y.1 y.2.1.val y.2.2.val
    if inv then conj u else u
  else 0

theorem eval_forward (a b c e : Label) (x y : ChannelPath) :
    channels.supported F a b c e x y = value (supportedNum false a b c e x y) / 18 := by
  unfold VariableSlots.supported supportedNum F rules
  split <;> simp

theorem eval_inverse (a b c e : Label) (x y : ChannelPath) :
    channels.supported G a b c e x y = value (supportedNum true a b c e x y) / 18 := by
  unfold VariableSlots.supported supportedNum G inverseNumerator rules
  split <;> simp

private theorem triangle_num : ∀ (a b d : Label) (i : Slot), rules.allows a b d i → ∀ q : ChannelPath,
    supportedNum false a 0 b d (a,0,i) q = if q=(b,0,i) then scale else 0 := by decide +kernel

theorem triangle (a b d : Label) (i : Slot) (hi : rules.allows a b d i) (q : ChannelPath) :
    channels.supported F a 0 b d (a,0,i) q = if q=(b,0,i) then 1 else 0 := by
  rw [eval_forward,triangle_num a b d i hi]; split <;> norm_num

def dual (a : Label) : Label := if a.val < 3 then ⟨(3-a.val)%3,by omega⟩ else a

theorem involutive : Function.Involutive dual := by unfold Function.Involutive; decide +kernel

theorem vacuum_num : ∀ a : Label,
    supportedNum false a (dual a) a a (0,0,0) (0,0,0) =
      (if a = 3 then (((0,6),0),0) else scale) ∧
    supportedNum true (dual a) a (dual a) (dual a) (0,0,0) (0,0,0) =
      supportedNum false a (dual a) a a (0,0,0) (0,0,0) := by decide +kernel

end CatLib.IzumiXu
