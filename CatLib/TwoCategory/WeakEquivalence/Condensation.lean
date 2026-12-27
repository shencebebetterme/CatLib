/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Condensation.Biproduct
/-
Condensates of one object and their condensation monads.
-/
public import CatLib.TwoCategory.Classification.WeakEquivalence

@[expose] public section
/-! # Condensations -/

universe w u

open CategoryTheory Bicategory Limits CatLib.TwoCategory

namespace CatLib.TwoCategory.WeakEquivalence

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k}

/-- An object is a condensate of sums of copies of `x` exactly when it is the target of a
condensation of `x`. -/
theorem isCondensate_const_iff {x y : B} {ι : Sort*} [Nonempty ι]
    [HasFiniteBiproducts (y ⟶ x)] [HasFiniteBiproducts (x ⟶ y)] :
    B.IsCondensate (fun _ : ι => x) y ↔ Nonempty (Condensation x y) := by
  constructor
  · rintro ⟨n, a, f, g, s, r, h⟩
    exact ⟨Condensation.ofResolution (f := f) (g := g) s r h⟩
  · rintro ⟨c⟩
    exact LinearTwoCat.IsCondensate.of_condensation (Classical.arbitrary ι) c

end CatLib.TwoCategory.WeakEquivalence
