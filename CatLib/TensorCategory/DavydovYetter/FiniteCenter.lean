/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:42:14 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.CentralMonad
public import CatLib.FusionCategory.Equivalence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Finiteness of the relative center and the category of central modules

The target is a finite multitensor category and the source need only
be rigid with an existing centralizer. Neither unit needs to be simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [RigidCategory C] [FiniteMultitensorCategory k D]
  {F : C ⥤ D} [F.Monoidal] (p : HopfDouble.Relative F)

include p in
/-- The free central object on a projective separator is a projective
separator of the relative center. -/
theorem finite_center : FiniteAbelianCategory k (RelativeCenter F) := by
  obtain ⟨X, hx, h⟩ := FiniteAbelianCategory.exists_projective_separator (C := D) k
  let := p.adjunction.map_projective X hx
  exact FiniteAbelianCategory.ofProjectiveSeparator k (p.free.obj X)
    (h.leftAdjoint_obj p.adjunction)

open scoped HopfDouble.Relative
open Bimonad

attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear

theorem centralizer_rightExact : PreservesFiniteColimits p.adjunction.toMonad.toFunctor := by
  let := p.adjunction.isLeftAdjoint
  exact inferInstanceAs (PreservesFiniteColimits (p.free ⋙ RelativeCenter.forget F))

attribute [local instance] centralizer_rightExact

local notation "T" => Adjunction.toMonad (HopfDouble.Relative.adjunction p)

/-- The finite multitensor structure on modules over the central monad. -/
@[instance_reducible]
def finite_modules : FiniteMultitensorCategory k (T).Algebra := by
  let := MonadAlgebras.finiteAbelian k (T)
  let := ((hopf_iff (T)).mp p.hopf).some
  let := monoidalPreadditive_of_faithful (T).forget
  let := MonoidalLinear.ofFaithful k (T).forget
  let : IsMultitensorCategory k (T).Algebra := {}
  exact FiniteMultitensorCategory.ofExisting k (T).Algebra

/-- Semisimplicity transports along the comparison equivalence.
The tensor product remains the Eilenberg–Moore tensor product. -/
@[instance_reducible]
def multifusion_modules (ss : ∀ X : RelativeCenter F, IsFiniteSemisimple X) :
    MultifusionCategory k (T).Algebra := by
  let fm := finite_modules k p
  let : RigidCategory (T).Algebra := fm.rigid
  let : MonoidalPreadditive (T).Algebra := fm.monoidalPreadditive
  let e := p.equivalence
  let : e.functor.Additive := CatLib.Bar.comparisonAdditive p.adjunction
  let : e.symm.functor.Additive := e.toAdjunction.right_adjoint_additive
  let : IsMultifusionCategory k (T).Algebra := {
    semisimple := isFiniteSemisimple_of_equivalence e.symm ss }
  exact MultifusionCategory.ofExisting k _

end CatLib.DavydovYetter.Bar
