/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:30:42 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenTwistCoordinates
public import CatLib.TensorCategory.Ribbon.Reverse

/-! # Orientation of a specified tensor equivalence

Every linear tensor equivalence out of an odd-level even part is either
braided or braided after reversing the source. Its tensorator is unchanged.
For two realizations, equality at weight two detects the first case,
including preservation of all twists.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory FusionCenter
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {ℓ : ℕ} {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [b : BraidedCategory C] [d : BraidedCategory D]
    (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ) (e : Fin (ℓ/2+1) ≃ SimpleClass C)
    (h : categoryTable ℂ e = evenTable ℓ) (f : Fin (ℓ/2+1) ≃ SimpleClass D)
    (g : categoryTable ℂ f = evenTable ℓ)
    (r : RibbonStructure C) (s : RibbonStructure D)
    (E : C ≌ D) [m : E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear ℂ]

local notation "spinOne" => (⟨1,by omega⟩ : Fin (ℓ/2+1))
include odd pos h

/-- If the two braided categories are equivalent, the given tensor
equivalence is already braided. No condition on the target table is needed. -/
theorem even_preserves_iff :
    (∀ X Y, PreservesCrossing E.functor X Y) ↔ TensorCategory.IsBraidedEquivalent ℂ C D := by
  constructor
  · intro w
    let : E.functor.Braided := { m with braided := w }
    exact (TensorCategory.isBraidedEquivalent_iff ℂ C D).mpr ⟨E,inferInstance,inferInstance,inferInstance⟩
  · intro t
    apply (BraidingTransport.along_eq_iff E b d).mp
    apply (even_braided_equiv_iff_eq odd pos e h _ _).mp
    have q : @TensorCategory.IsBraidedEquivalent ℂ _ C _ _ _ _ D _ _ _ _
        (BraidingTransport.along E d) d := by
      let := BraidingTransport.along E d
      exact (TensorCategory.isBraidedEquivalent_iff_nonempty ℂ C D).mpr ⟨BraidingTransport.linear ℂ E d⟩
    exact @TensorCategory.IsBraidedEquivalent.trans ℂ _ C _ _ _ _ D _ _ _ _ C _ _ _ _
      (BraidingTransport.along E d) d b q t.symm

omit [E.functor.Additive] [E.functor.Linear ℂ] in
/-- Reversal is the only alternative, and the two possibilities are exclusive. -/
theorem even_preserves_reverse_iff :
    (∀ X Y, @PreservesCrossing C D _ _ _ _ (@reverseBraiding C _ _ b) d E.functor m X Y) ↔
      ¬ ∀ X Y, PreservesCrossing E.functor X Y := by
  rw [← BraidingTransport.along_eq_iff, ← BraidingTransport.along_eq_iff]
  exact ⟨fun p q => even_braiding_ne_reverse odd pos e h b (q.symm.trans p),
    fun q => (even_braiding_cases odd pos e h b _).resolve_left q⟩

omit [E.functor.Additive] [E.functor.Linear ℂ] in
/-- A tensor equivalence which does not preserve crossings sends each
inverse twist in the source to the target twist. -/
theorem even_map_reverse_twist (n : ¬ ∀ X Y, PreservesCrossing E.functor X Y) (X : C) :
    E.functor.map (r.θ.inv.app X) = s.θ.hom.app (E.functor.obj X) := by
  let := even_unique_pivot odd e h
  have t := (even_preserves_reverse_iff odd pos e h E).mpr n
  let u := r.reverse
  let := reverseBraiding C
  let : E.functor.Braided := { m with braided := t }
  exact u.map_of_unique_pivot s E.functor X

include g

/-- Classification by one simple twist. This applies before choosing
any tensor equivalence between the categories. -/
theorem even_braided_iff_twist_two :
    TensorCategory.IsBraidedEquivalent ℂ C D ↔ twistScalar ℂ r (e spinOne) = twistScalar ℂ s (f spinOne) := by
  rw [evenOrientation_iff odd pos e h f g]
  constructor
  · intro w
    rw [even_twist_two odd pos e h,even_twist_two odd pos f g,w]
  · intro w
    rw [← evenOrientation_of_twist odd pos e h r,← evenOrientation_of_twist odd pos f g s,w]

theorem even_ribbon_iff_twist_two :
    TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ ↔ twistScalar ℂ r (e spinOne) = twistScalar ℂ s (f spinOne) := by
  let := even_unique_pivot odd e h
  exact (r.ribbon_iff_braided_of_unique_pivot ℂ s).trans (even_braided_iff_twist_two odd pos e h f g r s)

theorem even_preserves_twist_iff :
    TensorCategory.PreservesTwist E.functor r.θ s.θ ↔ ∀ X Y, PreservesCrossing E.functor X Y := by
  constructor
  · intro w
    exact (even_preserves_iff odd pos e h E).mpr
      ((even_braided_iff_twist_two odd pos e h f g r s).mpr (even_label_twist odd e f h g E r s w _))
  · intro w
    let := even_unique_pivot odd e h
    let : E.functor.Braided := { m with braided := w }
    exact r.map_of_unique_pivot s E.functor

end CatLib.SlTwo
