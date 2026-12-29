/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:14:21 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.EquivalenceTransport
public import CatLib.TensorCategory.Ribbon.Properties
public import Mathlib.GroupTheory.GroupAction.Basic

/-! # Braided autoequivalences act on ribbon structures

The stabilizer consists of monoidal isomorphism classes of braided
autoequivalences which preserve the specified twist on all objects.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory RibbonStructure
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [CommSemiring k] {C : Type*} [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [Preadditive C] [Linear k C]

namespace BraidedAutEquivClass

def ribbonPerm (a : BraidedAutEquivClass k C) : Equiv.Perm (RibbonStructure C) :=
  Quotient.lift (fun F : LinearBraidedEquivalence k C C => equivOfBraided F.equiv) (by
    rintro F G ⟨e, _⟩
    apply Equiv.ext
    intro r
    apply (equivOfBraided_eq_iff F.equiv _ _).mpr
    intro X
    apply (cancel_mono (e.hom.app X)).mp
    refine (e.hom.naturality (r.θ.hom.app X)).trans ?_
    rw [map_equivOfBraided]
    exact (equivOfBraided G.equiv r).θ.hom.naturality (e.hom.app X)) a

instance : MulAction (BraidedAutEquivClass k C) (RibbonStructure C) where
  smul a r := a.ribbonPerm r
  one_smul r := by
    let F : LinearBraidedEquivalence k C C := .refl
    exact (equivOfBraided_eq_iff F.equiv r r).mpr fun _ => rfl
  mul_smul a b r := by
    refine Quotient.inductionOn₂ a b ?_
    intro F G
    apply (equivOfBraided_eq_iff (G.trans F).equiv r
      (equivOfBraided F.equiv (equivOfBraided G.equiv r))).mpr
    intro X
    change F.equiv.functor.map (G.equiv.functor.map _) = _
    rw [map_equivOfBraided, map_equivOfBraided]
    rfl

theorem of_smul_ribbon_iff (F : LinearBraidedEquivalence k C C) (r s : RibbonStructure C) :
    of F • r = s ↔ TensorCategory.PreservesTwist F.equiv.functor r.θ s.θ :=
  equivOfBraided_eq_iff F.equiv r s

end BraidedAutEquivClass

namespace RibbonStructure

/-- The group of linear ribbon autoequivalences up to monoidal isomorphism. -/
def autoSubgroup (k : Type*) [CommSemiring k] [Linear k C] (r : RibbonStructure C) :
    Subgroup (BraidedAutEquivClass k C) :=
  MulAction.stabilizer (BraidedAutEquivClass k C) r

@[simp] theorem of_mem_autoSubgroup (r : RibbonStructure C)
    (F : LinearBraidedEquivalence k C C) :
    BraidedAutEquivClass.of F ∈ r.autoSubgroup k ↔
      TensorCategory.PreservesTwist F.equiv.functor r.θ r.θ :=
  BraidedAutEquivClass.of_smul_ribbon_iff F r r

end RibbonStructure
end CatLib
