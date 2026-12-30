/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:53:48 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Equivariantization.Average
public import CatLib.FusionCategory.Unitarity.Equivariantization.Objects
public import CatLib.FusionCategory.Unitarity.HilbertPresentation
public import CatLib.TensorCategory.Equivariantization.Along
public import CatLib.TensorCategory.Equivariantization.Fusion

/-! # Unitarity of finite equivariantizations

For an action by complex linear tensor autoequivalences, a unitary
fusion representative of the original category supplies one for the
equivariantization. The action need not preserve the given dagger.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoricalGroupAction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Unitarity depends only on the composite, even when the middle
category has no dagger. -/
theorem Unitary.IsUnitary.assoc {A B D E : Type*}
    [Category* A] [Category* B] [Category* D] [Category* E]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D] [MonoidalCategory E]
    [DaggerCategory A] [DaggerCategory E] (F : A ⥤ B) (J : B ⥤ D) (H : D ⥤ E)
    [F.Monoidal] [J.Monoidal] [H.Monoidal] (h : Unitary.IsUnitary (F ⋙ J ⋙ H)) :
    Unitary.IsUnitary ((F ⋙ J) ⋙ H) := by
  refine ⟨h.map,?_,fun X Y => ?_⟩
  · simpa only [comp_ε,comp_η,Functor.comp_map,Functor.map_comp,Category.assoc] using h.unit
  · simpa only [comp_μ,comp_δ,Functor.comp_map,Functor.comp_obj,Functor.map_comp,
      Category.assoc] using h.tensor X Y

namespace EquivariantObject.UnitaryLifts

variable {G C : Type*} [Group G] [Category* C] [UnitaryFusionCategory C]
  [CategoricalGroupAction G C] [TensorGroupAction ℂ G C] (L : UnitaryLifts G C)
  [Fintype G]

instance : L.objects.ι.IsEquivalence := {}

/-- Linear monoidal equivalence forgetting the unitarity condition. -/
def equivalence : L.Category ≌ EquivariantObject G C := L.objects.ι.asEquivalence

instance : L.equivalence.functor.Additive := inferInstanceAs L.objects.ι.Additive
instance : L.equivalence.functor.Linear ℂ := inferInstanceAs (L.objects.ι.Linear ℂ)
instance : L.equivalence.functor.Monoidal := inferInstanceAs L.objects.ι.Monoidal

/-- The norm, adjoint and tensor product have their ordinary underlying
formulas. Fusion follows from the equivalence with the full equivariantization. -/
instance : UnitaryFusionCategory L.Category where
  toFusionCategory := FusionCategory.ofMonoidalEquivalence ℂ L.equivalence
  cstar := inferInstance
  unitaryMonoidal := inferInstance

/-- A graded Hilbert presentation of the original equivariantization. -/
def model : GradedHilbert.UnitaryModel (EquivariantObject G C) :=
  (GradedHilbert.UnitaryModel.ofUnitary L.Category).postcompose L.equivalence

/-- Forgetting the equivariance maps to the original unitary category
is a unitary tensor functor on this presentation. -/
theorem model_forget_unitary :
    Unitary.IsUnitary (L.model.tensorEquivalence.functor ⋙ forget G C) :=
  Unitary.IsUnitary.assoc (GradedHilbert.UnitaryModel.ofUnitary L.Category).tensorEquivalence.functor
    L.objects.ι (forget G C)
    ((show Unitary.IsUnitary (GradedHilbert.UnitaryModel.ofUnitary L.Category).tensorEquivalence.functor
      from GradedHilbert.UnitaryModel.ofUnitary_isUnitary L.Category).comp L.underlying_unitary)

end EquivariantObject.UnitaryLifts

namespace GradedHilbert.UnitaryModel

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (U : UnitaryModel C)
  (G : Type*) [Group G] [Finite G] [CategoricalGroupAction G C] [TensorGroupAction ℂ G C]

/-- A unitary functor between the Hilbert representatives that intertwines
both realization equivalences with the given forgetful functor. -/
def RealizesForget (V : UnitaryModel (EquivariantObject G C)) : Prop :=
  letI := Fintype.ofFinite G
  ∃ (F : V.Category ⥤ U.Category) (_ : F.Monoidal), F.Additive ∧ F.Linear ℂ ∧
    F.Faithful ∧ Unitary.IsUnitary F ∧ ∃ p :
      V.tensorEquivalence.functor ⋙ EquivariantObject.forget G C ≅ F ⋙ U.tensorEquivalence.functor,
    p.hom.IsMonoidal

/-- The unitary presentation can also realize the forgetful functor. -/
theorem exists_equivariantization :
    ∃ V : UnitaryModel (EquivariantObject G C), U.RealizesForget G V := by
  let := Fintype.ofFinite G
  let e := U.tensorEquivalence
  let := alongEquivalence G e
  let := tensorAlong G e ℂ
  obtain ⟨J,m,eq,lin,p,mon⟩ := lift G e ℂ
  let : J.asEquivalence.functor.Additive := J.additive_of_preserves_binary_products
  let : J.asEquivalence.functor.Monoidal := m
  let : J.asEquivalence.functor.Linear ℂ := lin
  let L := Classical.arbitrary (EquivariantObject.UnitaryLifts G U.Category)
  let T := L.model.tensorEquivalence.functor
  let F := EquivariantObject.forget G U.Category
  let H := EquivariantObject.forget G C
  let i : (T ⋙ J) ⋙ H ≅ (T ⋙ F) ⋙ e.functor :=
    Functor.associator T J H ≪≫ Functor.isoWhiskerLeft T p ≪≫
      (Functor.associator T F e.functor).symm
  have hm : i.hom.IsMonoidal := by
    change NatTrans.IsMonoidal ((Functor.associator T J H).hom ≫
      Functor.whiskerLeft T p.hom ≫ (Functor.associator T F e.functor).inv)
    infer_instance
  exact ⟨L.model.postcompose J.asEquivalence,T ⋙ F,inferInstanceAs (T ⋙ F).Monoidal,
    inferInstanceAs (T ⋙ F).Additive,
    inferInstanceAs ((T ⋙ F).Linear ℂ),inferInstanceAs (T ⋙ F).Faithful,L.model_forget_unitary,i,hm⟩

/-- Transport the given action to a unitary presentation and then
return along the induced comparison of equivariantizations. -/
def equivariantization : UnitaryModel (EquivariantObject G C) :=
  (U.exists_equivariantization G).choose

theorem equivariantization_forget : U.RealizesForget G (U.equivariantization G) :=
  (U.exists_equivariantization G).choose_spec

end GradedHilbert.UnitaryModel
end CatLib
