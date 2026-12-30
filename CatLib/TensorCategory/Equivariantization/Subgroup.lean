/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:25:17 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Abelian

/-! # Restriction of a categorical group action to a subgroup

Restricting an equivariant object keeps the same carrier and the same isomorphisms
at elements of the subgroup. Its tensor and braiding comparisons are identities.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory MonoidalLeftAction CategoricalGroupAction Limits
open scoped MonoidalLeftAction

set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] (H : Subgroup G) (C : Type*) [Category* C]
  [CategoricalGroupAction G C]

namespace SubgroupAction

abbrev liftObj (h : Discrete H) : Discrete G := Discrete.mk (h.as : G)

abbrev liftHom {a b : Discrete H} (f : a ⟶ b) : liftObj H a ⟶ liftObj H b :=
  eqToHom (congrArg (liftObj H) (Discrete.ext (Discrete.eq_of_hom f)))

/-- Restrict the action to `H`, keeping the original multiplication and unit comparisons. -/
scoped instance action : CategoricalGroupAction H C where
  actionObj a X := liftObj H a ⊙ₗ X
  actionHomLeft f X := liftHom H f ⊵ₗ X
  actionHomRight a {_ _} f := liftObj H a ⊴ₗ f
  actionHom {a b X Y} i f := liftHom H i ⊙ₗₘ f
  actionAssocIso a b X := αₗ (liftObj H a) (liftObj H b) X
  actionUnitIso X := λₗ[Discrete G] X
  actionHom_def i f := actionHom_def (liftHom H i) f
  actionHomRight_id a X := actionHomRight_id (liftObj H a) X
  id_actionHomLeft a X := id_actionHomLeft (liftObj H a) X
  actionHom_comp i j f g := by
    rw [Subsingleton.elim (liftHom H (i ≫ j)) (liftHom H i ≫ liftHom H j)]
    exact actionHom_comp _ _ f g
  actionAssocIso_hom_naturality i j f :=
    actionAssocIso_hom_naturality (liftHom H i) (liftHom H j) f
  actionUnitIso_hom_naturality f := actionUnitIso_hom_naturality (C := Discrete G) f
  whiskerLeft_actionHomLeft a {_ _} i X :=
    whiskerLeft_actionHomLeft (liftObj H a) (liftHom H i) X
  whiskerRight_actionHomLeft a i X :=
    whiskerRight_actionHomLeft (liftObj H a) (liftHom H i) X
  associator_actionHom a b c X :=
    associator_actionHom (liftObj H a) (liftObj H b) (liftObj H c) X
  leftUnitor_actionHom a X := leftUnitor_actionHom (liftObj H a) X
  rightUnitor_actionHom a X := rightUnitor_actionHom (liftObj H a) X

scoped instance actLinear (k : Type*) [Semiring k] [Preadditive C] [Linear k C]
    [∀ g : G, (act C g).Linear k] (h : H) : (act C h).Linear k :=
  inferInstanceAs ((act C (h : G)).Linear k)

scoped instance monoidal [MonoidalCategory C] [MonoidalGroupAction G C] :
    MonoidalGroupAction H C where
  monoidal h := inferInstanceAs (act C (h : G)).Monoidal
  mul_monoidal h i := inferInstanceAs (mulIso C (h : G) (i : G)).hom.IsMonoidal
  one_monoidal := inferInstanceAs (oneIso G C).hom.IsMonoidal

scoped instance tensor (k : Type*) [Field k] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [TensorGroupAction k G C] : TensorGroupAction k H C where
  linear h := inferInstanceAs ((act C (h : G)).Linear k)

scoped instance braided [MonoidalCategory C] [BraidedCategory C]
    [MonoidalGroupAction G C] [IsBraidedGroupAction G C] : IsBraidedGroupAction H C where
  braided h := IsBraidedGroupAction.braided (h : G)

end SubgroupAction

open scoped SubgroupAction

/-- Forget the equivariance data outside `H`. -/
def restrict : EquivariantObject G C ⥤ EquivariantObject H C where
  obj X := ⟨X.obj, fun h => X.u (h : G), fun g h => X.mul (g : G) (h : G)⟩
  map f := ⟨f.hom, fun h => f.comm (h : G)⟩

instance : (restrict H C).Faithful where
  map_injective {X Y f g} h := by
    have hh := congrArg (fun p : (restrict H C).obj X ⟶ (restrict H C).obj Y => p.hom) h
    exact Hom.ext hh

instance [Preadditive C] [HasBinaryProducts C] : (restrict H C).Additive where
  map_add := by intros; rfl

instance (k : Type*) [Semiring k] [Preadditive C] [HasBinaryProducts C] [Linear k C]
    [∀ g : G, (act C g).Linear k] : (restrict H C).Linear k where
  map_smul := by intros; rfl

section Monoidal

variable [MonoidalCategory C] [MonoidalGroupAction G C]

/-- Equivariance for the tensor and the unit only involves the acting element. -/
def restrictCore : (restrict H C).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f Y := by simp; rfl
  μIso_hom_natural_right X f := by simp; rfl
  associativity X Y Z := by simp; rfl
  left_unitality X := by simp; rfl
  right_unitality X := by simp; rfl

instance : (restrict H C).Monoidal := (restrictCore H C).toMonoidal

instance [BraidedCategory C] [IsBraidedGroupAction G C] : (restrict H C).Braided where
  braided X Y := by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl

/-- Restricting equivariance and then forgetting it keeps the same carrier. -/
def restrictForget : restrict H C ⋙ forget H C ≅ forget G C := Iso.refl _

instance restrictForget_monoidal : (restrictForget H C).hom.IsMonoidal where
  unit := by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp
  tensor X Y := by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp

end Monoidal
end CatLib.EquivariantObject
