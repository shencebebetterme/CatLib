/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:53:54 +08:00
-/
module

public import CatLib.FusionCategory.CentralImage.Criterion
public import CatLib.TensorCategory.ExactSequence.Central.Fusion

/-! # Identification of the recovered monoidal structure with the negative product -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe v u w
variable {C : Type u} {B : Type w} [Category.{v} C] [Category.{v} B]
    [MonoidalCategory C] [MonoidalCategory B] {F : C ⥤ B} [F.Monoidal]
    {I : B ⥤ C} (a : F ⊣ I)
local notation "H" => unitInternalHom a
local notation "L" => inducedUnitAlgebra a

theorem central_ext {A : C} [MonObj A] (u v : CentralMonObj A)
    (h : ∀ X : C, (u.half.β X).hom = (v.half.β X).hom) : u = v := by
  have w : u.half = v.half := by
    generalize u.half = b at *
    generalize v.half = c at *
    cases b
    cases c
    congr
    exact funext fun X => Iso.ext (h X)
  cases u
  cases v
  congr

variable [BraidedCategory C] [RigidCategory C] (p : UnitCrossing F)
include p

theorem UnitCrossing.comm : IsCommMonObj (L).X where
  mul_comm := by
    have h := CentralMonObj.comm (A:=(L).X)
    change ((CentralMonObj.crossing (L).X).β (L).X).hom ≫ _ = _ at h
    rw [p.negative,Iso.inv_comp_eq] at h
    exact h.symm

@[instance_reducible] def reverseStructure (A : Mon C) [IsCommMonObj A.X] : CentralMonObj A.X := by
  let c := RightModules.commutative_reverse A.X
  letI := reverseBraiding C
  letI := c
  exact RightModules.braidedCentralMonObj A

theorem UnitCrossing.structure_eq :
    letI := p.comm a
    centralUnit a = reverseStructure (L) := by
  let := p.comm a
  exact central_ext _ _ (p.negative a)

variable [Abelian C] [Abelian B] [RigidCategory B] [MonoidalPreadditive B]
    [I.Faithful] [PreservesFiniteColimits I]

@[instance_reducible] def UnitCrossing.negativeStrong :
    letI := p.comm a
    letI := RightModules.negativeMonoidal (L).X
    (modules a).Monoidal := by
  letI := p.comm a
  let q : ∀ u : CentralMonObj (L).X, u = centralUnit a →
      letI := u
      letI := CentralMonObj.monoidal (R:=(L).X)
      (modules a).Monoidal := by
    rintro _ rfl
    exact strong a
  exact q (reverseStructure (L)) (p.structure_eq a).symm

end CatLib.TensorFunctor
