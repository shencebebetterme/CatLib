/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:01:21 +08:00
-/
module

public import CatLib.Models.IzumiXu.Galois.Realization
public import CatLib.FusionCategory.FusionMultiplicity.MixedSlot

/-! # Two tensor invariants for Izumi–Xu specializations

The exceptional line is the only simple with multiplicity greater than
one in its square. Either generator of the pointed part gives the same
mixed associator entry, so this entry and the exceptional loop are
invariants even when tensor equivalences do not preserve the labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Galois
open CategoryTheory MonoidalCategory FusionMultiplicity FusionTable TensorCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open FusionMultiplicity.Rules.Recoupling
variable (s : Branch) (σ τ : ℂ ≃+* ℂ)

def Generator (a : Label) : Prop := a = 1 ∨ a = 2

theorem left_absorbs {a : Label} (h : Generator a) : (rules s).SingleSlot a 3 3 0 := by
  rcases h with rfl|rfl <;> cases s <;> unfold Rules.SingleSlot <;> decide +kernel

theorem right_absorbs {a : Label} (h : Generator a) : (rules s).SingleSlot 3 a 3 0 := by
  rcases h with rfl|rfl <;> cases s <;> unfold Rules.SingleSlot <;> decide +kernel

theorem mixed {a : Label} (h : Generator a) :
    (coefficients s σ).F a 3 a 3 (3,0,0) (3,0,0) = σ omega := by
  change σ ((channels s).supported (F s) a 3 a 3 (3,0,0) (3,0,0)) = _
  apply congrArg σ
  unfold F
  rw [(evaluation s).forward]
  have e : (channels s).supported (symbols s).numerator a 3 a 3 (3,0,0) (3,0,0) =
      Coeff.phase Coeff.scale := by
    rcases h with rfl|rfl <;> cases s <;> decide +kernel
  rw [e]
  norm_num [Coeff.phase,Coeff.scale,Coeff.value,Coeff.realPart,Coeff.ground]

variable {s σ τ} (E : Space s σ ≌ Space s τ) [E.functor.Monoidal] [E.functor.Linear ℂ]
include E

theorem rule_map (a b c : Label) : rule s (labelMap E a) (labelMap E b) (labelMap E c) =
    rule s a b c := by
  exact ((channels s).slots_card _ _ _).symm.trans
    ((slots_labelMap E a b c).trans ((channels s).slots_card _ _ _))

theorem label_three : labelMap E 3 = 3 := by
  have e : ∀ i : Label, rule s i i i = rule s 3 3 3 → i = 3 := by
    cases s <;> decide +kernel
  exact e _ (rule_map E 3 3 3)

theorem label_generator : Generator (labelMap E 1) := by
  have e : ∀ i : Label, rule s i i i = rule s 1 1 1 → Generator i := by
    cases s <;> unfold Generator <;> decide +kernel
  exact e _ (rule_map E 1 1 1)

def exceptionalIso : E.functor.obj (line s σ 3) ≅ line s τ 3 :=
  labelMapIso E 3 ≪≫ eqToIso (congrArg (line s τ) (label_three E))

theorem phase_eq : σ omega = τ omega := by
  have a : Generator 1 := Or.inl rfl
  exact (mixed s σ a).symm.trans
    ((mixed_slot_eq E (labelMapIso E 1) (exceptionalIso E) (labelMapIso E 1)
        (left_absorbs s a) (right_absorbs s a)
        (left_absorbs s (label_generator E)) (right_absorbs s (label_generator E))).trans
      (mixed s τ (label_generator E)))

theorem dimension_eq : σ ((s.mult:ℂ) + t s) = τ ((s.mult:ℂ) + t s) := by
  let := E.functor.additive_of_preserves_binary_products
  let := GradedVec.simple_line ℂ (3:Label)
  obtain ⟨p,hp⟩ := SelfPairing.transport_trace ℂ E.functor (pairing s σ) (exceptionalIso E)
  exact (loop s σ).symm.trans (hp.trans ((SelfPairing.trace_eq_of_iso ℂ p (pairing s τ)
    (Iso.refl _)).trans (loop s τ)))

omit E in
theorem necessary (H : IsTensorEquivalent ℂ (Space s σ) (Space s τ)) :
    σ omega = τ omega ∧ σ ((s.mult:ℂ) + t s) = τ ((s.mult:ℂ) + t s) := by
  obtain ⟨e,m,a,l⟩ := (isTensorEquivalent_iff _ _ _).mp H
  exact ⟨phase_eq e,dimension_eq e⟩

end CatLib.IzumiXu.Galois
