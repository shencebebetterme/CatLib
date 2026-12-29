/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:30:20 +08:00
-/
module

public import CatLib.TensorCategory.CategorificationClasses
public import CatLib.FusionCategory.Finiteness.PointedRank
public import CatLib.Modular.TwistTransport

/-! # Pullback of a ribbon structure with prescribed simple twist scalars

A tensor equivalence preserving the marking realizes the same tuple
of twist scalars on the source category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]

theorem Categorification.BasedEquivalent.ribbonChoices {I R : Type*} [Ring R]
    {B : BasedRingData I R} {P : Categorification B k C} {Q : Categorification B k D}
    (h : P.BasedEquivalent Q) [BraidedCategory D] (s : RibbonStructure D) :
    ∃ t : RibbonChoices C, letI := t.1
      ∃ E : LinearBraidedEquivalence k C D,
        (∀ j, SimpleClass.mapEquivalence E.equiv.functor (P.indices j) = Q.indices j) ∧
        ∀ j, twistScalar k t.2 (P.indices j) = twistScalar k s (Q.indices j) := by
  obtain ⟨E,l,⟨m⟩,i⟩ := h
  obtain ⟨⟨b,r⟩,⟨br⟩,tw⟩ := exists_ribbonChoices s E.functor
  have eq (j) : SimpleClass.mapEquivalence E.functor (P.indices j) = Q.indices j :=
    SimpleClass.eq_of_nonempty_rep_iso ⟨SimpleClass.mapRepIso E.functor _ ≪≫ (i j).some⟩
  let F : LinearBraidedEquivalence k C D :=
    { equiv := E
      braided := br
      linear := l
      additive := Functor.additive_of_preserves_binary_products _ }
  refine ⟨⟨b,r⟩,F,eq,fun j => ?_⟩
  exact (twistScalar_map_equivalence r s E tw _).symm.trans (congrArg (twistScalar k s) (eq j))

end CatLib
