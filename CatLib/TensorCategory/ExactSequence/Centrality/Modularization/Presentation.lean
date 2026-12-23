/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:37:58 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Modularization.Diagram
public import CatLib.TensorCategory.Center.RegularFactorization

/-! # The modularization attached to a presentation by a finite group action -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.CenterAction
open CategoryTheory MonoidalCategory FusionCenter
open scoped CenterAction
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 7000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {B C D : Type*}
    [Category* B] [Category* C] [Category* D]
    [FusionCategory k B] [FusionCategory k C] [FusionCategory k D]
    {G : Type} [Group G] [Fintype G] [CategoricalGroupAction G D] [TensorGroupAction k G D]
    (i : B ⥤ C) [i.Monoidal] [i.Additive] [i.Linear k] (F : C ⥤ D) [F.Monoidal]
    [F.Additive] [IsTensorFunctor k F]
    (W : EquivariantObject G D ⥤ C) [W.Monoidal] [W.IsEquivalence] [W.Linear k]

local notation "M" => comparison G D ⋙ FusionCenter.mapEquivalence W
local notation "U" => forget G (Center D)
local notation "E" => EquivariantObject G (Center D)

omit [CharZero k] [W.Linear k] in
include k in
theorem dominant :
    DominantBySubobjects ((M) ⋙ Center.forget C) := by
  obtain ⟨p,_⟩ := vertical W
  intro X
  obtain ⟨Z,f,m⟩ := carrier_dominant G k (W.objPreimage X)
  exact ⟨Z,(W.objObjPreimageIso X).inv ≫ W.map f ≫ p.inv.app Z,inferInstance⟩

/-- The upper row is given by forgetting equivariance in the center. Its
embedding into the original center uses the same equivalence as the lower row. -/
def Presents : Prop :=
  letI : BraidedFusionCategory k (E) := .ofExisting k _
  letI := isTensorFunctor_of_fusion k (U)
  letI := (TensorFunctor.kernel k (U)).isMonoidal
  letI := (TensorFunctor.kernel k (U)).rigidCategory
  letI := (TensorFunctor.kernel k (U)).fusionCategory k
  TensorExactSequence.Modularization k i F (tensorKernel (U)).ι (U) (M)

theorem presents (s : TensorExactSequence i F)
    (q : MonoidallyIsomorphic (W ⋙ F) (forget G D)) :
    Presents k i F W := by
  let : BraidedFusionCategory k (E) := .ofExisting k _
  let := isTensorFunctor_of_fusion k (U)
  let := (TensorFunctor.kernel k (U)).isMonoidal
  let := (TensorFunctor.kernel k (U)).rigidCategory
  let := (TensorFunctor.kernel k (U)).fusionCategory k
  let : (FusionCenter.mapEquivalence W).Additive := Functor.additive_of_preserves_binary_products _
  apply TensorExactSequence.modularization_of_dimension k i F (tensorKernel (U)).ι (U) (M)
    s (kernel_sequence k G (Center D)) _ _ (dominant k W) (square W q)
  · obtain ⟨a,ha⟩ := q
    exact fun X => kernel k W a X.property
  · let : W.asEquivalence.functor.Monoidal := inferInstanceAs W.Monoidal
    let : W.asEquivalence.functor.Linear k := inferInstanceAs (W.Linear k)
    let : W.asEquivalence.functor.Additive := Functor.additive_of_preserves_binary_products _
    have d := fusionGlobalFPDim_equivalence k W.asEquivalence
    rw [← d,globalFPDim k G D,kernel_dimension k G (Center D)]

end CatLib.EquivariantObject.CenterAction
