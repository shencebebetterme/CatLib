/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:21:43 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Gauging

/-! # Crossed braidings from the trivial action

For the trivial `G`-action, an ordinary braiding is a crossed braiding
precisely when the grading has central support. After gauging, the braiding
on a homogeneous `X` of degree `g` contains the additional factor `Y.u g`
from the equivariant structure on `Y`.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, section 8.24.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory CategoricalGroupAction
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section Action
variable (G : Type*) [Group G] (C : Type*) [Category* C]

/-- The trivial categorical action has `T g = 𝟭 C` and identity comparison maps. -/
@[instance_reducible] def CategoricalGroupAction.trivial : CategoricalGroupAction G C where
  actionObj _ X := X
  actionHomLeft _ X := 𝟙 X
  actionHomRight _ {_ _} f := f
  actionHom _ g := g
  actionAssocIso _ _ _ := Iso.refl _
  actionUnitIso _ := Iso.refl _

attribute [local instance] CategoricalGroupAction.trivial

/-- Changing the order of two trivial actions is the identity of `X`. -/
@[simp] theorem CategoricalGroupAction.trivial_conjugationIso (h g : G) (X : C) :
    (conjugationIso C h g).hom.app X = 𝟙 X := by
  change 𝟙 X ≫ 𝟙 X ≫ 𝟙 X = 𝟙 X
  simp

variable [MonoidalCategory C]

/-- The action by identity tensor functors has `μ X Y = 𝟙 (X ⊗ Y)`. -/
@[instance_reducible] def MonoidalGroupAction.trivial : MonoidalGroupAction G C := by
  letI (g : G) : (act C g).Monoidal := inferInstanceAs (𝟭 C).Monoidal
  exact {
    mul_monoidal := fun _ _ => {
      unit := by change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp
      tensor := by
        intro X Y
        change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
        simp }
    one_monoidal := {
      unit := by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp
      tensor := by
        intro X Y
        change 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
        simp } }

/-- The trivial action on a linear monoidal category is a tensor action. -/
@[instance_reducible] def TensorGroupAction.trivial (k : Type*) [Field k]
    (G : Type*) [Group G] (C : Type*) [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] : TensorGroupAction k G C where
  toMonoidalGroupAction := MonoidalGroupAction.trivial G C
  linear _ := inferInstanceAs ((𝟭 C).Linear k)

attribute [local instance] MonoidalGroupAction.trivial

/-- The trivial action fixes every braiding. -/
theorem IsBraidedGroupAction.trivial [BraidedCategory C] : IsBraidedGroupAction G C where
  braided _ X Y := by
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
    simp

end Action

attribute [local instance] CategoricalGroupAction.trivial MonoidalGroupAction.trivial
  TensorGroupAction.trivial

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]

namespace CrossedBraiding
section Central
variable {G : Type*} [Group G] (γ : FusionGrading k C G)

/-- With `T h = 𝟭 C`, translation forces each supported degree to be central. -/
theorem centralSupport_of_trivial (B : CrossedBraiding γ) (h : G) (i : SimpleClass C) :
    h * γ.degree i = γ.degree i * h := by
  have e := (γ.component_simple_rep _ i).mp (B.translate h ((γ.component_simple_rep _ i).mpr rfl))
  rw [← mul_inv_eq_iff_eq_mul]
  exact e.symm

variable [BraidedCategory C] (central : ∀ h i, h * γ.degree i = γ.degree i * h)

/-- The ordinary braiding defines `c(g,X,Y) = β_ X Y` if the support is central. -/
def ofCentralSupport : CrossedBraiding γ where
  translate h {g} {X} hx := by
    intro i hi
    have e := hx i hi
    subst g
    rw [central, mul_inv_cancel_right]
  cross {g X} _ Y := β_ X Y
  naturality_left _ _ f Y := braiding_naturality_left f Y
  naturality_right {g X Y Y'} _ f := braiding_naturality_right X f
  equivariance h {g X} _ Y := by
    rw [trivial_conjugationIso]
    change 𝟙 _ ≫ (β_ X Y).hom ≫ 𝟙 _ ≫ 𝟙 _ ▷ X = (β_ X Y).hom
    simp
  hexagon_forward {g X} _ Y Z := by
    change (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ 𝟙 _ ▷ X ≫ (α_ Y Z X).hom = _
    rw [id_whiskerRight, Category.id_comp]
    exact BraidedCategory.hexagon_forward X Y Z
  hexagon_reverse {g h X Y} _ _ Z := by
    change (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ 𝟙 _ ▷ (X ⊗ Y) ≫ (α_ Z X Y).inv = _
    rw [id_whiskerRight, Category.id_comp]
    exact BraidedCategory.hexagon_reverse X Y Z
  unit_right {g X} _ := by
    change (β_ X (𝟙_ C)).hom ≫ 𝟙 _ ▷ X = _
    rw [id_whiskerRight, Category.comp_id, braiding_tensorUnit_right]
  unit_left Y := by
    change (β_ (𝟙_ C) Y).hom ≫ 𝟙 _ ▷ (𝟙_ C) = _
    rw [id_whiskerRight, Category.comp_id, braiding_tensorUnit_left]

/-- For a braided `C`, central support is necessary and sufficient for the
existence of a crossed braiding for the trivial action. -/
theorem nonempty_trivial_iff :
    Nonempty (CrossedBraiding γ) ↔ ∀ h i, h * γ.degree i = γ.degree i * h :=
  ⟨fun ⟨B⟩ => centralSupport_of_trivial γ B, fun h => ⟨ofCentralSupport γ h⟩⟩

/-- On degree `g` the gauged braiding is `β_ X Y` followed by the action of `g` on `Y`. -/
theorem gauging_ofCentralSupport (X Y : EquivariantObject G C) {g : G}
    (hx : γ.component k C g X.obj) :
    letI := (ofCentralSupport γ central).gauging
    (β_ X Y).hom.hom = (β_ X.obj Y.obj).hom ≫ (Y.u g).hom ▷ X.obj := by
  rw [gauging_hom, exchange_homogeneous _ hx, withIso_hom]
  rfl

end Central

/-- Every grading of a braided fusion category by an abelian group admits
the ordinary braiding as a crossing for the trivial action. -/
def trivialAction {G : Type*} [CommGroup G] [BraidedCategory C] (γ : FusionGrading k C G) :
    CrossedBraiding γ :=
  ofCentralSupport γ (fun _ _ => mul_comm _ _)

end CrossedBraiding
end CatLib
