/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:15:44 +08:00
-/
module

public import CatLib.Classification.InvariantEquivalence
public import CatLib.FusionCategory.Morita.BimoduleRealization
public import CatLib.FusionCategory.Morita.CenterPairClasses

/-! # Full faithfulness of the center on equivalence classes

For indecomposable nonzero multifusion categories the center bijects
nonzero semisimple bimodule classes with closed multifusion bimodule
classes over their centers. The inverse is characterized by a tensor
equivalence intertwining the central functors.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R965 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction linearModule rightAdd
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4700
set_option synthInstance.maxSize 3072

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type v} [Category.{v} C] [Category.{v} D]
    [MultifusionCategory k C] [MultifusionCategory k D]
    (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (nc : ¬ IsZero (𝟙_ C)) (nd : ¬ IsZero (𝟙_ D))

include nc nd in
theorem centerPairMap_surjective : Function.Surjective (centerPairMap (k := k) hc hd) := by
  intro p
  induction p using Quotient.inductionOn with
  | h P =>
    obtain ⟨M, m, F, _, _, _, _, w⟩ := exists_of_centerPair hc hd nc nd P.functor P.closed P.braided
    have h : P.IsEquivalent (closedPair hc hd ⟨M,m⟩) :=
      ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, w⟩
    exact ⟨nonzeroClass ⟨M,m⟩, (ClosedCenterPair.classOf_eq_iff _ _).mpr h.symm⟩

/-- Kong–Zheng full faithfulness, with the tensor product on bimodule
endofunctors given by functional composition. -/
def centerPairEquiv : NonzeroClasses k C D ≃ ClosedCenterPair.Classes k C D :=
  Equiv.ofBijective (centerPairMap hc hd)
    ⟨centerPairMap_injective hc hd, centerPairMap_surjective hc hd nc nd⟩

@[simp] theorem centerPairEquiv_nonzeroClass (M : NonzeroRepresentative k C D) :
    centerPairEquiv hc hd nc nd (nonzeroClass M) = (closedPair hc hd M).classOf := rfl

/-- The inverse class of a closed pair is represented by precisely
the bimodules whose endofunctors realize the given pair. -/
theorem centerPairEquiv_symm_classOf_iff
    (P : ClosedCenterPair k C D) (M : NonzeroRepresentative k C D) :
    (centerPairEquiv hc hd nc nd).symm P.classOf = nonzeroClass M ↔
      P.IsEquivalent (closedPair hc hd M) := by
  rw [Equiv.symm_apply_eq, centerPairEquiv_nonzeroClass, ClosedCenterPair.classOf_eq_iff]

include nc nd in
/-- The center pair is a complete invariant with no further restrictions
on the closed classes. This also gives representatives and their uniqueness. -/
theorem classifiedBy_centerPair :
    ClassifiedBy (nonzeroSetoid k C D) (fun M => (closedPair hc hd M).classOf) (fun _ => True) :=
  ClassifiedBy.ofLabels (centerPairEquiv hc hd nc nd) (fun _ => rfl)

end CatLib.FiniteSemisimpleBimoduleCategory
