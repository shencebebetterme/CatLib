/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:43:07 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.FiniteCenter
public import CatLib.TensorCategory.DavydovYetter.Ocneanu
public import CatLib.FusionCategory.Center.MultifusionColumn
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Semisimplicity of the centralizer of a functor

For a multifusion target the forgetful functor sends every
monomorphism to a split mono. Relative injectivity then gives
ordinary injectivity in the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [MultifusionCategory k C] [MultifusionCategory k D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]

local notation "a" => FusionCategory.centralInductionAdjunction k C
local notation "U" => RelativeCenter.forget F

theorem center_injective [IsSplitMono ((a).unit.app (𝟙_ (Center C)))]
    (B : RelativeCenter F) : Injective B := by
  constructor
  intro X Y f i hi
  let : Injective ((U).obj X) :=
    FusionCenter.injective_of_fullyFaithful_to_multifusion k (𝟭 D) _
  let : IsSplitMono ((U).map i) :=
    IsSplitMono.mk' ⟨Injective.factorThru (𝟙 _) _, Injective.comp_factorThru ..⟩
  exact injective_of_split k F B i f

/-- The relative center is multifusion whenever the central
induction unit of the source splits. -/
theorem multifusion_of_split [IsSplitMono ((a).unit.app (𝟙_ (Center C)))] :
    IsMultifusionCategory k (RelativeCenter F) := by
  let := finite_center k (centralizer k F)
  let : IsMultitensorCategory k (RelativeCenter F) := {}
  exact {
    semisimple := fun X => FusionCenter.semisimple_of_injectives
      (center_injective k F) (LocallyFinite.finite_length (k := k) X) }

/-- GHS Lemma 3.17, in the relative center. -/
theorem multifusion_center [CharZero k] : IsMultifusionCategory k (RelativeCenter F) := by
  let := FusionCategory.centralInductionUnit_split k (𝟙_ (Center C))
  exact multifusion_of_split k F

/-- GHS Lemma 3.17, in the category of central monad modules. -/
@[instance_reducible]
def multifusion_central_modules [CharZero k] (p : HopfDouble.Relative F) :
    MultifusionCategory k p.adjunction.toMonad.Algebra :=
  multifusion_modules k p (multifusion_center k F).semisimple

end CatLib.DavydovYetter.Bar
