/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:20:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.BraidedComparison
import Mathlib.CategoryTheory.CommSq
public import CatLib.CategoryTheory.Monoidal.Braid.PreservesCrossing
public import CatLib.CategoryTheory.Monoidal.BraidingPullback
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.CategoryTheory.Linear.BraidedGenerators

/-! # Bijections on braiding structures for equivalences and reversed tensor order -/

@[expose] public section
noncomputable section
namespace CatLib.BraidingTransport
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- Restriction along a strong monoidal equivalence, with no quotient by autoequivalences. -/
def along (e : C ≌ D) [e.functor.Monoidal] : BraidedCategory D ≃ BraidedCategory C where
  toFun := pullBraiding e.functor
  invFun b := letI := b; Bimonad.transported e
  left_inv b := by
    let := b
    let := BraidedCategory.ofFullyFaithful e.functor
    let : e.functor.Braided := TensorGenerators.pullBraided e.functor
    let := inverseBraided e
    exact pullBraiding_of_braided e.inverse
  right_inv b := by
    let := b
    let := Bimonad.transported e
    let := Bimonad.forward_braided e
    exact pullBraiding_of_braided e.functor

/-- Test a specific tensorator, even when the underlying functor admits
other strong monoidal structures. -/
theorem along_eq_iff (e : C ≌ D) [m : e.functor.Monoidal] (b : BraidedCategory C)
    (d : BraidedCategory D) :
    along e d = b ↔ ∀ X Y, @PreservesCrossing C D _ _ _ _ b d e.functor m X Y := by
  constructor
  · rintro rfl
    let := d
    let := along e d
    let : e.functor.Braided := TensorGenerators.pullBraided e.functor
    exact Functor.LaxBraided.braided (F := e.functor)
  · intro p
    let := b
    let := d
    let : e.functor.Braided := { m with braided := p }
    exact pullBraiding_of_braided e.functor

/-- Regard a fixed linear tensor equivalence as braided for the pulled back
structure, with its original action on objects, morphisms and tensors. -/
def linear (k : Type*) [CommSemiring k] [Preadditive C] [Linear k C]
    [Preadditive D] [Linear k D] (e : C ≌ D) [e.functor.Monoidal]
    [e.functor.Additive] [e.functor.Linear k] (d : BraidedCategory D) :
    letI := d
    letI := along e d
    LinearBraidedEquivalence k C D := by
  let := d
  let := along e d
  exact { equiv := e, braided := TensorGenerators.pullBraided e.functor }

/-- Reversing the braiding commutes with restriction along a tensor equivalence. -/
theorem along_reverseBraiding (e : C ≌ D) [e.functor.Monoidal] (d : BraidedCategory D) :
    along e (@reverseBraiding D _ _ d) = @reverseBraiding C _ _ (along e d) := by
  let := d
  let := along e d
  let : e.functor.Braided := TensorGenerators.pullBraided e.functor
  apply (along_eq_iff _ _ _).mpr
  intro X Y
  have sq : CommSq (μ e.functor Y X) (β_ (e.functor.obj Y) (e.functor.obj X)).hom
      (e.functor.mapIso (β_ Y X)).hom (μ e.functor X Y) :=
    ⟨Functor.LaxBraided.braided (F := e.functor) Y X⟩
  exact sq.vert_inv.w

/-- Reversing tensor order reverses the arguments of the crossing. -/
def reverse (C : Type*) [Category* C] [MonoidalCategory C] :
    BraidedCategory C ≃ BraidedCategory Cᴹᵒᵖ where
  toFun b := letI := b; inferInstance
  invFun b := {
    braiding X Y := (b.braiding (mop Y) (mop X)).unmop
    braiding_naturality_right X _ _ f := congrArg Quiver.Hom.unmop
      (b.braiding_naturality_left f.mop (mop X))
    braiding_naturality_left f Z := congrArg Quiver.Hom.unmop
      (b.braiding_naturality_right (mop Z) f.mop)
    hexagon_forward X Y Z := congrArg Quiver.Hom.unmop (b.hexagon_reverse (mop Z) (mop Y) (mop X))
    hexagon_reverse X Y Z := congrArg Quiver.Hom.unmop (b.hexagon_forward (mop Z) (mop Y) (mop X)) }
  left_inv _ := rfl
  right_inv _ := rfl

end CatLib.BraidingTransport
