/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The left planar trace of a planar pivotal 2-category is cyclic, and so are the 2-spherical traces
and the trace pairing of a pivotal 2-category.
-/
public import CatLib.TwoCategory.Gray.ActionPasting
public import CatLib.TwoCategory.Gray.Spherical.Pairing
public import CatLib.TwoCategory.Gray.Prefusion

@[expose] public section
/-! # Cyclicity of the planar and the 2-spherical traces -/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

namespace TensorActions

variable [Bicategory.Strict B] {M : TensorActions B} {P : M.PlanarPivotal} (V : Pivotal P)

/-- The back 2-spherical trace of a pivotal 2-category is cyclic: for 2-morphisms `α : f ⟹ g`
and `β : g ⟹ f` the composites `α ≫ β` and `β ≫ α` have the same back trace. -/
theorem Pivotal.backTrace_comp_comm {A X : B} {f g : A ⟶ X} (α : f ⟶ g) (β : g ⟶ f) :
    V.backTrace (α ≫ β) = V.backTrace (β ≫ α) := by
  unfold Pivotal.backTrace
  rw [Functor.map_comp, comp_whiskerRight, Functor.map_comp, comp_whiskerRight]
  exact P.toPlanarPivotal.rightTrace_comp_comm _ _

/-- The trace pairing of a prefusion 2-category with a pivotal structure is symmetric: for
2-morphisms `α : f ⟹ g` and `β : g ⟹ f` the pairing `⟨α, β⟩`, the trace of the 2-endomorphism
`α · β` of `g`, is the pairing `⟨β, α⟩`, the trace of the 2-endomorphism `β · α` of `f`. -/
theorem IsPrefusion.tracePairing_comm {k : Type*} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {A X : B}
    (f g : A ⟶ X) (α : f ⟶ g) (β : g ⟶ f) :
    h.tracePairing V f g α β = h.tracePairing V g f β α := by
  unfold IsPrefusion.tracePairing
  rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, V.backTrace_comp_comm β α]

end TensorActions

end CategoryTheory.Bicategory
