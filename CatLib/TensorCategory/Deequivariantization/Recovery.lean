/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:19:41 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Adjunction
public import CatLib.TensorCategory.Equivariantization.Rigid
public import CatLib.TensorCategory.Module.TensorFunctorReconstruction

/-! # Recovering a category from its equivariantization

Let `U : Cᴳ ⥤ C` be the forgetful functor. The regular function algebra is
the internal End of `𝟙` for the action `Y ⊙ X = U Y ⊗ X`, hence has carrier
`Ind 𝟙`. Its module comparison is an equivalence because induction is
faithful and has a right adjoint. This argument through Beck's theorem
requires neither semisimplicity nor invertibility of the group order.

See EGNO, *Tensor Categories*, §§4.15, 7.10, 8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction

set_option backward.isDefEq.respectTransparency false

namespace TensorFunctor
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)

/-- Postcomposition on the internal Homs `[𝟙,V]` is the action of the right adjoint on maps. -/
theorem unitInternalHom_map {V W : D} (f : V ⟶ W) :
    letI := leftAction F
    (ModuleInternalHom.functor (unitInternalHom a)).map f = R.map f := by
  let := leftAction F
  apply (unitInternalHom a W).homEquiv.injective
  change (unitInternalHom a W).homEquiv
    ((unitInternalHom a W).homEquiv.symm ((unitInternalHom a V).eval ≫ f)) = _
  rw [Equiv.apply_symm_apply, unitInternalHom_eval]
  change ((ρ_ _).hom ≫ a.counit.app V) ≫ f =
    (ρ_ _).hom ≫ (F.map (R.map f) ≫ a.counit.app W) ≫ 𝟙 _
  rw [Category.assoc, Category.comp_id]
  exact congrArg ((ρ_ (F.obj (R.obj V))).hom ≫ ·) (a.counit.naturality f).symm

/-- For `F ⊣ R` with `F` tensor, the internal Hom functor `[𝟙,−]` is naturally `R`. -/
def unitInternalHomIso : letI := leftAction F
    ModuleInternalHom.functor (unitInternalHom a) ≅ R := by
  letI := leftAction F
  exact NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, unitInternalHom_map]

end TensorFunctor

namespace EquivariantObject
variable (G C : Type*) [Group G] [Finite G] [Category* C] [CategoricalGroupAction G C] [Abelian C]

/-- The unit of `Ind ⊣ U` includes the identity summand. -/
theorem induction_unit (X : C) : (inductionAdjunction G C).unit.app X = inductionι G X := by
  change inductionι G X ≫ 𝟙 _ = _
  rw [Category.comp_id]

/-- The counit of `U ⊣ Ind` projects to the identity summand. -/
theorem coinduction_counit (X : C) :
    (coinductionAdjunction G C).counit.app X = inductionπ G X := by
  change 𝟙 _ ≫ inductionπ G X = _
  rw [Category.id_comp]

instance coinduction_splitEpi (X : C) : IsSplitEpi ((coinductionAdjunction G C).counit.app X) :=
  IsSplitEpi.mk' ⟨inductionι G X, by rw [coinduction_counit]; exact inductionι_π G X⟩

/-- Induction is faithful because the counit of `U ⊣ Ind` is split epic. -/
instance induction_faithful : (induction G C).Faithful where
  map_injective {X Y} f p e := by
    let a := coinductionAdjunction G C
    apply (cancel_epi (a.counit.app X)).mp
    exact ((a.counit.naturality f).symm.trans
      (congrArg (fun q => (forget G C).map q ≫ a.counit.app Y) e)).trans (a.counit.naturality p)

variable [MonoidalCategory C] [MonoidalGroupAction G C]

/-- The regular function algebra on `G` inside `Cᴳ`, realized as `[𝟙,𝟙] = Ind(𝟙)`. -/
abbrev regularAlgebra : Mon (EquivariantObject G C) :=
  TensorFunctor.inducedUnitAlgebra (coinductionAdjunction G C)

/-- The canonical action `Y ⊙ X = U Y ⊗ X` of `Cᴳ` on `C`. -/
@[instance_reducible] def forgetAction : MonoidalLeftAction (EquivariantObject G C) C :=
  TensorFunctor.leftAction (forget G C)

attribute [local instance] forgetAction

local notation "H" => TensorFunctor.unitInternalHom (coinductionAdjunction G C)

/-- The right adjoint of `U` is also left adjoint to `U`. Thus the internal Hom
`[𝟙,−]` preserves finite colimits, including reflexive coequalizers. -/
instance unitInternalHom_preserves : PreservesFiniteColimits (ModuleInternalHom.functor (H)) := by
  let := (inductionAdjunction G C).isLeftAdjoint
  exact preservesFiniteColimits_of_natIso
    (TensorFunctor.unitInternalHomIso (coinductionAdjunction G C)).symm

/-- The comparison `X ↦ Ind X` is an equivalence of `Cᴳ`-module categories
`C ≃ (Cᴳ)_{Ind 𝟙}` for an action on a rigid abelian monoidal category. -/
def regularModules [RigidCategory C] :
    ModuleEquivalence (EquivariantObject G C) C (RightModules (regularAlgebra G C).X) := by
  letI : (ModuleInternalHom.functor (H)).Faithful := {
    map_injective := fun {X Y} f g e => by
      rw [TensorFunctor.unitInternalHom_map, TensorFunctor.unitInternalHom_map] at e
      exact (induction G C).map_injective e }
  exact {
    toModuleFunctor := ModuleInternalHom.comparisonModuleFunctor (H)
    isEquivalence := (ModuleInternalHom.reconstructionOfFaithful (H)).isEquivalence_functor }

/-- The underlying categorical equivalence sends `X` to the induced right module. -/
def recovery [RigidCategory C] : C ≌ RightModules (regularAlgebra G C).X :=
  (regularModules G C).toFunctor.asEquivalence

@[simp] theorem recovery_obj [RigidCategory C] (X : C) :
    ((recovery G C).functor.obj X).A = (induction G C).obj X := rfl

theorem recovery_map [RigidCategory C] {X Y : C} (f : X ⟶ Y) :
    ((recovery G C).functor.map f).f = (induction G C).map f :=
  TensorFunctor.unitInternalHom_map (coinductionAdjunction G C) f

end EquivariantObject
end CatLib
