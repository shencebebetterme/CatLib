/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The action of a finite tensor category on a linear abelian category, right exact in each
variable, is exact in the variable of the tensor category.
-/
public import CatLib.TensorCategory.ActionExact
public import CatLib.TensorCategory.TC.Cells

@[expose] public section
/-! # Actions of a finite tensor category are exact in the acting variable -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

variable {k : Type w} [Field k]

open scoped MonoidalLeftAction MonoidalRightAction

variable (A : FinTensorCat.{w, v, u} k) {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear k M]

/-- Acting on the left with a monomorphism of a finite tensor category `A` on an object of
`M` gives a monomorphism, when the action is right exact in the variable of `A`. -/
theorem FinTensorCat.mono_actionHomLeft_of_isRightExactBilinear
    [MonoidalLeftAction A.carrier M]
    (hM : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A.carrier M))
    {a a' : A.carrier} (f : a ⟶ a') (hf : Mono f) (m : M) : Mono (f ⊵ₗ m) := by
  obtain ⟨h⟩ := A.rigid
  have h1 : ∀ z : A.carrier, Mono (f ▷ z) := fun z => by
    have := (tensorRightAdjunction (ᘁz) z).rightAdjoint_preservesLimits
    have : (tensorRight z).PreservesMonomorphisms :=
      preservesMonomorphisms_of_preservesLimitsOfShape (tensorRight z)
    exact inferInstanceAs (Mono ((tensorRight z).map f))
  have h2 : Epi (fᘁ) := epi_rightAdjointMate f h1
  refine mono_actionHomLeft_of_epi_rightAdjointMate f (fun n => ?_) m
  have := (hM.2 n).2.2
  exact inferInstanceAs
    (Epi (((MonoidalLeftAction.curriedAction A.carrier M).flip.obj n).map (fᘁ)))

/-- The left action of a finite tensor category `A` on a linear abelian category `M`, right
exact and linear in each variable, is exact in the variable of `A`: for every object `m` of
`M` the functor `a ↦ a ⊙ₗ m` preserves finite limits. -/
theorem FinTensorCat.preservesFiniteLimits_leftAction_flip_obj [MonoidalLeftAction A.carrier M]
    (hab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hM : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A.carrier M)) (m : M) :
    PreservesFiniteLimits ((MonoidalLeftAction.curriedAction A.carrier M).flip.obj m) := by
  have := (hM.2 m).1
  have := (hM.2 m).2.2
  have : ((MonoidalLeftAction.curriedAction A.carrier M).flip.obj m).PreservesMonomorphisms :=
    ⟨fun f hf => A.mono_actionHomLeft_of_isRightExactBilinear hM f hf m⟩
  exact preservesFiniteLimits_of_preservesMonomorphisms A.isFiniteAbelian.abelian hab _

end CatLib.TensorCategory
