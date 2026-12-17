/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:30:34 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization
public import CatLib.TensorCategory.Module.ModuleBaseChange

/-! # Twisting a module by an algebra action

An action `ρ : G →* End A` by algebra automorphisms induces a genuine
categorical action on `C_A`: `T g` twists the module structure by
`ρ(g⁻¹)`. The free module `X ⊗ A` is equivariant by `1 ⊗ ρ(g)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory CategoricalGroupAction MonObj
set_option backward.isDefEq.respectTransparency false

variable {C G : Type*} [Category* C] [MonoidalCategory C] [Group G]
  (A : Mon C) (ρ : G →* End A)

/-- The automorphism of the carrier induced by `g`. -/
abbrev actHom (g : G) : A.X ⟶ A.X := (ρ g).asHom.hom

@[simp] theorem actHom_one : actHom A ρ 1 = 𝟙 A.X := by
  rw [actHom, map_one]
  rfl

@[reassoc] theorem actHom_comp (g h : G) : actHom A ρ g ≫ actHom A ρ h = actHom A ρ (h*g) := by
  unfold actHom
  rw [map_mul]
  rfl

/-- Each element acts by an isomorphism, with inverse supplied by the inverse element. -/
def actIso (g : G) : A.X ≅ A.X where
  hom := actHom A ρ g
  inv := actHom A ρ g⁻¹
  hom_inv_id := by rw [actHom_comp, inv_mul_cancel, actHom_one]
  inv_hom_id := by rw [actHom_comp, mul_inv_cancel, actHom_one]

/-- The action of `g` on right modules changes scalars along `ρ(g⁻¹)`. -/
def twist (g : G) : RightModules A.X ⥤ RightModules A.X :=
  RightModules.restrictScalars (actHom A ρ g⁻¹)

/-- Reindexing a twist along an equality does not change the underlying map. -/
def twistCongr {g h : G} (e : g = h) (M : RightModules A.X) :
    (twist A ρ g).obj M ⟶ (twist A ρ h).obj M where
  f := 𝟙 M.A
  h := by
    subst h
    change 𝟙 M.A ▷ A.X ≫ _ = _ ≫ 𝟙 M.A
    rw [id_whiskerRight, Category.id_comp, Category.comp_id]

/-- Twisting successively by `h` and `g` gives the twist by `g*h`. -/
def twistMul (g h : G) (M : RightModules A.X) :
    (twist A ρ (g*h)).obj M ≅ (twist A ρ g).obj ((twist A ρ h).obj M) :=
  Monad.Algebra.isoMk (Iso.refl M.A) (by
    change 𝟙 M.A ▷ A.X ≫ M.A ◁ actHom A ρ g⁻¹ ≫ M.A ◁ actHom A ρ h⁻¹ ≫ M.a =
      (M.A ◁ actHom A ρ (g*h)⁻¹ ≫ M.a) ≫ 𝟙 M.A
    rw [id_whiskerRight, Category.id_comp, Category.comp_id, ← whiskerLeft_comp_assoc,
      actHom_comp, mul_inv_rev])

/-- The identity twist acts by the identity on carriers. -/
def twistOne (M : RightModules A.X) : (twist A ρ 1).obj M ≅ M :=
  Monad.Algebra.isoMk (Iso.refl M.A) (by
    change 𝟙 M.A ▷ A.X ≫ M.a = (M.A ◁ actHom A ρ 1⁻¹ ≫ M.a) ≫ 𝟙 M.A
    rw [id_whiskerRight, inv_one, actHom_one, whiskerLeft_id, Category.comp_id])

/-- Restriction of scalars supplies a coherent action on `C_A`.
All associativity and unit constraints are identities on carriers. -/
@[instance_reducible] def action : CategoricalGroupAction G (RightModules A.X) where
  actionObj g M := (twist A ρ g.as).obj M
  actionHomLeft f M := twistCongr A ρ (Discrete.eq_of_hom f) M
  actionHomRight g {_ _} f := (twist A ρ g.as).map f
  actionHom {_ h} {_ _} _ f := {
    f := f.f
    h := by
      rename_i g X Y e
      change f.f ▷ A.X ≫ Y.A ◁ actHom A ρ h.as⁻¹ ≫ Y.a =
        (X.A ◁ actHom A ρ g.as⁻¹ ≫ X.a) ≫ f.f
      rw [Discrete.eq_of_hom e, ← whisker_exchange_assoc, Category.assoc,
        RightModules.hom_comm A.X f] }
  actionAssocIso g h := twistMul A ρ g.as h.as
  actionUnitIso := twistOne A ρ
  actionHom_def _ f := Monad.Algebra.Hom.ext (Category.id_comp f.f).symm
  actionHomRight_id _ _ := Monad.Algebra.Hom.ext rfl
  id_actionHomLeft _ _ := Monad.Algebra.Hom.ext rfl
  actionHom_comp _ _ _ _ := Monad.Algebra.Hom.ext rfl
  actionAssocIso_hom_naturality _ _ f := Monad.Algebra.Hom.ext
    ((Category.comp_id f.f).trans (Category.id_comp f.f).symm)
  actionUnitIso_hom_naturality f := Monad.Algebra.Hom.ext
    ((Category.id_comp f.f).trans (Category.comp_id f.f).symm)
  whiskerLeft_actionHomLeft _ {_ _} _ M := Monad.Algebra.Hom.ext (by
    change 𝟙 M.A = 𝟙 M.A ≫ 𝟙 M.A ≫ 𝟙 M.A
    simp)
  whiskerRight_actionHomLeft _ _ M := Monad.Algebra.Hom.ext (by
    change 𝟙 M.A = 𝟙 M.A ≫ 𝟙 M.A ≫ 𝟙 M.A
    simp)
  associator_actionHom _ _ _ M := Monad.Algebra.Hom.ext (by
    change 𝟙 M.A ≫ 𝟙 M.A ≫ 𝟙 M.A = 𝟙 M.A ≫ 𝟙 M.A
    simp)
  leftUnitor_actionHom _ M := Monad.Algebra.Hom.ext (Category.id_comp (𝟙 M.A)).symm
  rightUnitor_actionHom _ M := Monad.Algebra.Hom.ext (Category.id_comp (𝟙 M.A)).symm

/-- The category `(C_A)ᴳ` of semilinear equivariant right modules. -/
abbrev EquivariantModules := letI := action A ρ; EquivariantObject G (RightModules A.X)

/-- The semilinear structure map on the free module is `1 ⊗ ρ(g)`. -/
def freeIso (X : C) (g : G) :
    (twist A ρ g).obj ((rightModuleMonad A.X).free.obj X) ≅
      (rightModuleMonad A.X).free.obj X :=
  Monad.Algebra.isoMk (whiskerLeftIso X (actIso A ρ g)) (by
    change (X ◁ actHom A ρ g) ▷ A.X ≫ (α_ X A.X A.X).hom ≫ X ◁ μ[A.X] =
      ((X ⊗ A.X) ◁ actHom A ρ g⁻¹ ≫ (α_ X A.X A.X).hom ≫ X ◁ μ[A.X]) ≫ X ◁ actHom A ρ g
    simp only [Category.assoc, associator_naturality_middle_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp]
    rw [IsMonHom.mul_hom, tensorHom_def', Category.assoc (A.X ◁ actHom A ρ g),
      ← whiskerLeft_comp_assoc,
      actHom_comp, mul_inv_cancel, actHom_one, whiskerLeft_id, Category.id_comp])

/-- The equivariant free module `X ⊗ A`. -/
def freeObject (X : C) : EquivariantModules A ρ := by
  letI := action A ρ
  exact {
    obj := (rightModuleMonad A.X).free.obj X
    u := freeIso A ρ X
    mul g h := by
      apply Monad.Algebra.Hom.ext
      change X ◁ actHom A ρ h ≫ X ◁ actHom A ρ g = 𝟙 _ ≫ X ◁ actHom A ρ (g*h)
      rw [← whiskerLeft_comp, actHom_comp, Category.id_comp] }

/-- Extension of scalars with the canonical semilinear equivariance. -/
def comparison : C ⥤ EquivariantModules A ρ := by
  letI := action A ρ
  exact {
    obj := freeObject A ρ
    map := fun {X Y} f => {
      hom := (rightModuleMonad A.X).free.map f
      comm g := by
        apply Monad.Algebra.Hom.ext
        exact whisker_exchange f (actHom A ρ g) }
    map_id := fun X => EquivariantObject.Hom.ext ((rightModuleMonad A.X).free.map_id X)
    map_comp := fun f p => EquivariantObject.Hom.ext ((rightModuleMonad A.X).free.map_comp f p) }

end CatLib.GaloisAlgebra
