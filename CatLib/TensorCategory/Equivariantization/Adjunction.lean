/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:10:40 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Induction

/-! # Frobenius reciprocity for equivariantization

For finite `G`, the orbit sum `Ind X` is both left and right adjoint to
`U : Cᴳ ⥤ C`. A map out of the orbit sum is determined by its restriction
to the identity summand, and a map into it by the corresponding projection.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Limits CategoricalGroupAction

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C] [Abelian C]
  [Finite G]

theorem induction_map_hom (G : Type*) [Group G] [Finite G] [CategoricalGroupAction G C]
    {X Y : C} (f : X ⟶ Y) :
    ((induction G C).map f).hom =
      biproduct.map (f := orbit G X) (g := orbit G Y) (fun i => (act C i).map f) := rfl

/-- All summand inclusions are translates of the adjunction unit. -/
@[reassoc] theorem map_inductionι (X : C) (g : G) :
    (act C g).map (inductionι G X) ≫ (inductionAction X g).hom =
      biproduct.ι (orbit G X) g := by
  apply (cancel_epi ((act C g).map ((oneIso G C).hom.app X))).mp
  rw [← Category.assoc, ← Functor.map_comp, inductionι, Iso.hom_inv_id_app_assoc,
    ι_inductionAction, map_oneIso, Category.assoc,
    CategoricalGroupAction.eqToHom_comp (mul_one g) (biproduct.ι (orbit G X))]

private theorem π_transport (X : C) {i j : G} (h : i = j) :
    biproduct.π (orbit G X) i ≫ eqToHom (congrArg (fun t => (act C t).obj X) h) =
      biproduct.π (orbit G X) j := by
  subst j
  simp

/-- All summand projections are translates of the adjunction counit. -/
@[reassoc] theorem map_inductionπ (X : C) (g : G) :
    (inductionAction X g).inv ≫ (act C g).map (inductionπ G X) =
      biproduct.π (orbit G X) g := by
  apply (cancel_epi (inductionAction X g).hom).mp
  rw [Iso.hom_inv_id_assoc, inductionπ, Functor.map_comp, map_oneIso, ← Category.assoc,
    ← inductionAction_π, Category.assoc, π_transport X (mul_one g)]

/-- Extend `f : X ⟶ U Y` to `Ind X ⟶ Y` by `T g f ≫ u g` on summand `g`. -/
def inductionDesc {X : C} {Y : EquivariantObject G C} (f : X ⟶ Y.obj) :
    (induction G C).obj X ⟶ Y where
  hom := biproduct.desc (f := orbit G X) (fun g => (act C g).map f ≫ (Y.u g).hom)
  comm g := by
    apply mapBiproduct_ext (act C g) (orbit G X)
    intro h
    change _ ≫ (inductionAction X g).hom ≫ _ = _
    rw [ι_inductionAction_assoc, biproduct.ι_desc, ← Category.assoc ((act C g).map _)
      ((act C g).map _), ← Functor.map_comp, biproduct.ι_desc, Functor.map_comp,
      Category.assoc, Y.mul]
    exact ((mulIso C g h).hom.naturality_assoc f _).symm

/-- Extend `f : U Y ⟶ X` to `Y ⟶ Ind X` by `(u g)⁻¹ ≫ T g f` in component `g`. -/
def inductionLift {X : C} {Y : EquivariantObject G C} (f : Y.obj ⟶ X) :
    Y ⟶ (induction G C).obj X where
  hom := biproduct.lift (f := orbit G X) (fun g => (Y.u g).inv ≫ (act C g).map f)
  comm g := by
    apply biproduct.hom_ext
    intro i
    obtain ⟨h, rfl⟩ := (Equiv.mulLeft g).surjective i
    change _ ≫ biproduct.π _ (g*h) = (_ ≫ (inductionAction X g).hom) ≫ biproduct.π _ (g*h)
    rw [Category.assoc, biproduct.lift_π, Category.assoc, inductionAction_π, ← Category.assoc
      ((act C g).map _) ((act C g).map _), ← Functor.map_comp, biproduct.lift_π,
      Functor.map_comp, Category.assoc]
    apply (cancel_epi ((act C g).map (Y.u h).hom)).mp
    rw [← Category.assoc, Y.mul, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc
      ((act C g).map _) ((act C g).map _), ← Functor.map_comp, Iso.hom_inv_id,
      (act C g).map_id, Category.id_comp]
    exact ((mulIso C g h).hom.naturality f).symm

@[reassoc (attr := simp)] theorem inductionι_desc {X : C} {Y : EquivariantObject G C}
    (f : X ⟶ Y.obj) : inductionι G X ≫ (inductionDesc (Y := Y) f).hom = f := by
  change (_ ≫ biproduct.ι (orbit G X) 1) ≫ biproduct.desc _ = _
  rw [Category.assoc, biproduct.ι_desc, u_one, (oneIso G C).hom.naturality f,
    Iso.inv_hom_id_app_assoc]
  rfl

@[reassoc (attr := simp)] theorem inductionLift_π {X : C} {Y : EquivariantObject G C}
    (f : Y.obj ⟶ X) : (inductionLift (Y := Y) f).hom ≫ inductionπ G X = f := by
  change biproduct.lift _ ≫ biproduct.π (orbit G X) 1 ≫ _ = _
  rw [biproduct.lift_π_assoc, Category.assoc, (oneIso G C).hom.naturality f, ← u_one,
    Iso.inv_hom_id_assoc]
  rfl

/-- Frobenius reciprocity `Hom(Ind X,Y) ≃ Hom(X,U Y)` by restriction. -/
def inductionHomEquiv (X : C) (Y : EquivariantObject G C) :
    ((induction G C).obj X ⟶ Y) ≃ (X ⟶ Y.obj) where
  toFun p := inductionι G X ≫ p.hom
  invFun f := inductionDesc f
  right_inv := inductionι_desc
  left_inv p := by
    apply Hom.ext
    apply biproduct.hom_ext'
    intro i
    dsimp only [inductionDesc]
    rw [biproduct.ι_desc, Functor.map_comp, Category.assoc, ← p.comm]
    change _ ≫ (inductionAction X i).hom ≫ _ = _
    rw [map_inductionι_assoc]

/-- Frobenius reciprocity `Hom(U Y,X) ≃ Hom(Y,Ind X)` by coextension. -/
def coinductionHomEquiv (Y : EquivariantObject G C) (X : C) :
    (Y.obj ⟶ X) ≃ (Y ⟶ (induction G C).obj X) where
  toFun f := inductionLift f
  invFun p := p.hom ≫ inductionπ G X
  left_inv := inductionLift_π
  right_inv p := by
    apply Hom.ext
    apply biproduct.hom_ext
    intro i
    dsimp only [inductionLift]
    rw [biproduct.lift_π, Functor.map_comp]
    apply (cancel_epi (Y.u i).hom).mp
    rw [Iso.hom_inv_id_assoc, p.comm_assoc]
    change _ = _ ≫ (inductionAction X i).hom ≫ _
    rw [← map_inductionπ X i, Iso.hom_inv_id_assoc]

variable (G C : Type*) [Group G] [Finite G] [Category* C] [CategoricalGroupAction G C] [Abelian C]

/-- The orbit sum is left adjoint to the forgetful functor. -/
def inductionAdjunction : induction G C ⊣ forget G C :=
  Adjunction.mkOfHomEquiv {
    homEquiv := inductionHomEquiv
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply Hom.ext
      apply biproduct.hom_ext'
      intro i
      dsimp only [inductionHomEquiv, inductionDesc, Equiv.symm_apply_apply, comp_hom,
        Equiv.symm_apply_eq, Equiv.coe_fn_symm_mk]
      rw [induction_map_hom, biproduct.ι_desc, biproduct.ι_map_assoc, biproduct.ι_desc,
        Functor.map_comp, Category.assoc]
    homEquiv_naturality_right := fun f g => (Category.assoc _ f.hom g.hom).symm }

/-- The same orbit sum is right adjoint to the forgetful functor. -/
def coinductionAdjunction : forget G C ⊣ induction G C :=
  Adjunction.mkOfHomEquiv {
    homEquiv := coinductionHomEquiv
    homEquiv_naturality_left_symm := fun f g => Category.assoc f.hom g.hom _
    homEquiv_naturality_right := by
      intro Y X X' f g
      apply Hom.ext
      apply biproduct.hom_ext
      intro i
      dsimp only [coinductionHomEquiv, inductionLift, comp_hom, Equiv.coe_fn_mk]
      rw [induction_map_hom, biproduct.lift_π, Category.assoc, biproduct.map_π,
        biproduct.lift_π_assoc, Functor.map_comp, Category.assoc] }

end CatLib.EquivariantObject
