/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:51:18 +08:00
-/
module

public import CatLib.TwoCategory.Condensation.Splitting
public import CatLib.TwoCategory.Semisimple
public import CatLib.TensorCategory.Semisimple.SemisimpleDuality
public import CatLib.CategoryTheory.Bicategory.Presemisimple.HomDimUniform
public import CatLib.CategoryTheory.Bicategory.Presemisimple.ScalarEnd

/-! # Connected separable monads have simple splittings

A connected monad has a one-dimensional space of maps from the identity.
By adjunction this is the endomorphism space of the right leg. Whiskering
with that leg is faithful on 2-cells by the split counit.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory

variable (k : Type*) [Field k] {B : Type*} [Bicategory B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  [LocallyFiniteSemisimple k B] {X Y : B}

/-- The target of a condensation with simple right leg is simple. -/
theorem Condensation.simpleObject_of_simple_right [IsAlgClosed k] (c : Condensation X Y)
    (h : Simple c.g) : SimpleObject Y := by
  have := LocallyFiniteSemisimple.homSemisimple (k := k) Y Y
  have := LocallyFiniteSemisimple.finite (k := k) Y X
  have : Simple (𝟙 Y ≫ c.g) := Simple.of_iso (λ_ c.g)
  refine HasSimpleBiproducts.simple_of_end_scalar k ?_ fun φ => ?_
  · exact fun hz => Simple.not_isZero (𝟙 Y ≫ c.g) (LocallyAdditive.isZero_whiskerRight c.g hz)
  · obtain ⟨t, ht⟩ := endomorphism_simple_eq_smul_id k (φ ▷ c.g)
    refine ⟨t, c.whiskerRight_injective ?_⟩
    change φ ▷ c.g = (t • 𝟙 (𝟙 Y)) ▷ c.g
    rw [LocallyLinear.smul_whiskerRight, id_whiskerRight, ht]

variable {A : X ⟶ X} {m : MonObj A}

/-- The space of units of the monad computes the endomorphism dimension
of the right leg of any separable splitting. -/
theorem SeparableSplitting.end_finrank (s : SeparableSplitting m) :
    Module.finrank k (s.g ⟶ s.g) = Module.finrank k (𝟙 X ⟶ A) :=
  (Linear.homCongr k (ρ_ s.g).symm (Iso.refl s.g)).finrank_eq.trans <|
    (s.splitting.adj.homEquivLinear k (𝟙 X) s.g).finrank_eq.trans <|
      (Linear.homCongr k (Iso.refl (𝟙 X)) s.splitting.ψ).finrank_eq

/-- Connectedness implies simplicity of both the right leg and the
splitting object. No commutativity or ambient tensor product is required. -/
theorem SeparableSplitting.simple_of_connected [IsAlgClosed k] (s : SeparableSplitting m)
    (h : Module.finrank k (𝟙 X ⟶ A) = 1) : Simple s.g ∧ SimpleObject s.target := by
  have right := (LocallyFiniteSemisimple.semisimple (k := k) s.g).simple_of_end_finrank_one k
    ((s.end_finrank k).trans h)
  exact ⟨right, s.adj.toCondensation.simpleObject_of_simple_right k right⟩

end CatLib.TwoCategory
