/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:40:06 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal
public import CatLib.HopfAlgebra.ComoduleTensor.Lift
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-! # The tensor equivalence between representations of a group and of its group algebra

The representation of the group algebra extends the given action linearly.
Both tensor comparisons are the identity on vector spaces since the basis
elements of the group algebra are group-like. No finiteness of the group is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations

open CategoryTheory MonoidalCategory
open scoped MonoidAlgebra TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) (G : Type v) [Field k] [Group G]

/-- Extend the action of `G` linearly to the group algebra, keeping the underlying space. -/
def groupAlgebraFunctor : FDRep k G ⥤ FiniteModuleRep k k[G] where
  obj X := {
    V := X.V.obj
    finite := inferInstanceAs (FiniteDimensional k X)
    ρ := Representation.asAlgebraHom X.ρ }
  map {X Y} f := {
    hom := f.hom.hom
    comm := Rep.to_Module_monoidAlgebra_map_aux X Y X.ρ Y.ρ f.hom.hom.hom
      (fun g => congrArg (fun p => p.hom.hom) (f.comm g)) }
  map_id _ := FiniteModuleRep.hom_ext rfl
  map_comp _ _ := FiniteModuleRep.hom_ext rfl

local notation "L" => groupAlgebraFunctor k G

@[simp] theorem groupAlgebra_single (X : FDRep k G) (g : G) :
    ((L).obj X).ρ (MonoidAlgebra.single g 1) = X.ρ g :=
  Representation.asAlgebraHom_single_one X.ρ g

instance groupAlgebraFunctor_linear : (L).Linear k where
  map_smul _ _ := FiniteModuleRep.hom_ext rfl

instance groupAlgebraFunctor_faithful : (L).Faithful where
  map_injective h := Action.hom_ext _ _ (ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) h))

instance groupAlgebraFunctor_full : (L).Full where
  map_surjective {X Y} f := by
    refine ⟨⟨ObjectProperty.homMk f.hom, fun g => ?_⟩, FiniteModuleRep.hom_ext rfl⟩
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := f.comm (MonoidAlgebra.single g 1) x
    rw [groupAlgebra_single, groupAlgebra_single] at h
    exact h

instance groupAlgebraFunctor_essSurj : (L).EssSurj where
  mem_essImage V := by
    let ρ : Representation k G V.V := (MonoidAlgebra.lift k _ G).symm V.ρ
    refine ⟨FDRep.of ρ, ⟨FiniteModuleRep.isoMk (Iso.refl V.V) fun a x => ?_⟩⟩
    change (MonoidAlgebra.lift k _ G ρ a) x = V.ρ a x
    rw [show MonoidAlgebra.lift k _ G ρ = V.ρ from (MonoidAlgebra.lift k _ G).apply_symm_apply _]

instance groupAlgebraFunctor_equivalence : (L).IsEquivalence where

/-- The counit of a group element is one, giving the identity comparison on units. -/
def groupAlgebraUnitIso : 𝟙_ (FiniteModuleRep k k[G]) ≅ (L).obj (𝟙_ (FDRep k G)) := by
  have h : (FiniteModuleRep.unit k k[G]).ρ = ((L).obj (𝟙_ (FDRep k G))).ρ := by
    apply (MonoidAlgebra.lift k _ G).symm.injective
    apply MonoidHom.ext
    intro g
    refine Eq.trans ?_ (groupAlgebra_single k G (𝟙_ (FDRep k G)) g).symm
    apply LinearMap.ext
    change ∀ x : k, Coalgebra.counit (R := k) (MonoidAlgebra.single g (1 : k)) * x = x
    intro x
    rw [(MonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) g).counit_eq_one, one_mul]
  exact FiniteModuleRep.isoMk (Iso.refl _) fun a x => DFunLike.congr_fun (DFunLike.congr_fun h a) x

/-- The tensor comparison identifies the diagonal group action with the coproduct action. -/
def groupAlgebraTensorIso (X Y : FDRep k G) :
    (L).obj X ⊗ (L).obj Y ≅ (L).obj (X ⊗ Y) := by
  have h : (FiniteModuleRep.tensor ((L).obj X) ((L).obj Y)).ρ = ((L).obj (X ⊗ Y)).ρ := by
    apply (MonoidAlgebra.lift k _ G).symm.injective
    apply MonoidHom.ext
    intro g
    refine Eq.trans ?_ (groupAlgebra_single k G (X ⊗ Y) g).symm
    change ((L).obj X).tensorAction ((L).obj Y)
      (Coalgebra.comul (R := k) (MonoidAlgebra.single g (1 : k))) = (X ⊗ Y).ρ g
    rw [(MonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) g).comul_eq_tmul_self,
      FiniteModuleRep.tensorAction_tmul, groupAlgebra_single, groupAlgebra_single]
    rfl
  exact FiniteModuleRep.isoMk (Iso.refl _) fun a x => DFunLike.congr_fun (DFunLike.congr_fun h a) x

instance groupAlgebraFunctor_monoidal : (L).Monoidal :=
  monoidalOfFiberIso (Action.forget (FGModuleCat.{u} k) G ⋙ (ModuleCat.isFG k).ι)
    L (FiniteModuleRep.forget k k[G]) (Iso.refl _) (groupAlgebraUnitIso k G)
    (groupAlgebraTensorIso k G) (by rfl) (by
      intro X Y
      change 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
      simp)

end CatLib.FiniteGroupRepresentations
