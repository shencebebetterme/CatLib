/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:51:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.GaugeDiagram

/-! # Third cohomology and change of associators

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §§3–4.
Here the allowed equivalences are carried by the identity functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C}

/-- The identity functor can be made monoidal between two structures. -/
def Related (u v : Structures A) : Prop :=
  Nonempty ((replace u.val).Comparison (replace v.val) (𝟭 C))

/-- The weaker equivalence of §3. -/
def structureSetoid (A : TensorReassociation C) : Setoid (Structures A) where
  r := Related
  iseqv := {
    refl u := ⟨identity (replace u.val)⟩
    symm := by
      rintro _ _ ⟨p⟩
      exact ⟨p.inverse (J := 𝟭 C) (Iso.refl _) (.refl : C ≌ C).fullyFaithfulFunctor⟩
    trans := by rintro _ _ _ ⟨p⟩ ⟨q⟩; exact ⟨p.comp q⟩ }

/-- Monoidal structures up to equivalence on the identity. -/
def Forms (A : TensorReassociation C) := Quotient (structureSetoid A)

variable [A.Coherent]

theorem related_iff (u v : Structures A) :
    Related u v ↔ Gauge (odd A) (even A)
      (associatorDiff (original A) u) (associatorDiff (original A) v) := by
  constructor
  · rintro ⟨p⟩
    exact (gauge_equivalence _ _).symm
      ⟨.of (constraint (A := replace u.val) (B := replace v.val) p),
        (associator_gauge_iff _ _ _).mpr (compatible_constraint p)⟩
  · intro h
    obtain ⟨c,e⟩ := (gauge_equivalence _ _).symm h
    exact ⟨ofCompatible _ ((associator_gauge_iff c u.val v.val).mp e)⟩

/-- The gauge action preserves the degree-three equation. -/
theorem threeCycle_gauge {b d : Aut (three A (𝟭 C))}
    (h : ThreeCycle A b) (k : Gauge (odd A) (even A) b d) : ThreeCycle A d := by
  obtain ⟨v,hv⟩ := (associatorEquiv A).surjective ⟨b,h⟩
  obtain ⟨c,hc⟩ := k
  let ff : (𝟭 C).FullyFaithful := (.refl : C ≌ C).fullyFaithfulFunctor
  let u := pullStructure (A := A) (B := A) c.asIso ff v
  have he := (associator_gauge_iff c u.val v.val).mpr (compatible_pull c.asIso ff v.val)
  rw [show diff (original A).val v.val = b from congrArg Subtype.val hv, hc] at he
  rw [mul_right_cancel he]
  exact (threeCycle_diff_iff _).mpr u.property

variable (A)

/-- The gauge quotient of ternary cocycles. -/
def hThree := Quotient (gaugeSetoid (odd A) (even A) (fun b : {x // ThreeCycle A x} => b.val))

/-- Davydov §4. The weak equivalence classes of associators form `h³(C)`. -/
def hThreeEquiv : Forms A ≃ hThree A :=
  Quotient.congr (associatorEquiv A) (related_iff (A := A))

end CatLib.Twisting
