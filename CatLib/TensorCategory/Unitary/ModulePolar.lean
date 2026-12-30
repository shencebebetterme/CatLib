/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:48:55 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Functor
public import CatLib.CategoryTheory.Dagger.Polar.Product
public import CatLib.TensorCategory.Unitary.ModuleFunctor
public import CatLib.TensorCategory.Module.RegularModuleFunctors
public import CatLib.TensorCategory.Module.Transformation

/-! # Positive roots and polar decomposition of module transformations

Equivariance holds for each polar factor. This uses pointwise functional
calculus only, without uniform bounds on the components or finiteness of
the source category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction CStarCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
set_option backward.isDefEq.respectTransparency false
variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [DaggerCategory C] [DaggerCategory M]
    [Preadditive N] [Linear ℂ N] [CStarCategory N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] [DaggerAction C N]

local notation "U" => ObjectProperty.FullSubcategory (unitaryFunctor C M N)
variable {F G : (unitaryFunctor C M N).FullSubcategory}

omit [DaggerCategory M] [MonoidalLeftAction C M] in
theorem actionLeft_preservesDagger (X : C) : PreservesDagger (actionLeft N X) :=
  fun f => (DaggerAction.acted X f).symm

/-- The natural positive root of an equivariant positive endomorphism is equivariant. -/
def moduleRoot (a : F ⟶ F) (h : ∀ m : M, Positive (a.hom.hom.app m)) : F ⟶ F :=
  ObjectProperty.homMk {
    hom := naturalRoot a.hom.hom h
    comm := by
      intro X m
      let s := actionLeft N X
      have u : PreservesDagger s := actionLeft_preservesDagger X
      symm
      apply ((root_positive (h m)).map u).intertwine (root_positive (h (X ⊙ₗ m)))
      rw [← s.map_comp, root_square, root_square]
      exact (a.hom.comm X m).symm }

theorem moduleRoot_square (a : F ⟶ F) (h : ∀ m : M, Positive (a.hom.hom.app m)) :
    moduleRoot a h ≫ moduleRoot a h = a :=
  ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (NatTrans.ext (funext fun m => root_square (h m))))

theorem moduleRoot_adjoint (a : F ⟶ F) (h : ∀ m : M, Positive (a.hom.hom.app m)) :
    dagger (moduleRoot a h) = moduleRoot a h :=
  ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (NatTrans.ext (funext fun m => (root_positive (h m)).adjoint)))

/-- Algebraic C*-positivity is inherited pointwise. -/
instance [∀ X : C, (actionLeft N X).Additive] [∀ X : C, (actionLeft N X).Linear ℂ] :
    PositiveDagger U where
  cstarPositive := by
    intro F G f
    let a := f ≫ dagger f
    have h : ∀ m : M, Positive (a.hom.hom.app m) := fun m => positive_square (f.hom.hom.app m)
    exact ⟨moduleRoot a h, by rw [moduleRoot_adjoint, moduleRoot_square]⟩

/-- Equivariance of the unitary factor of an isomorphism. -/
theorem phase_equivariant (a : F.obj.toFunctor ≅ G.obj.toFunctor)
    (h : IsModuleNatTrans C a.hom) :
    IsModuleNatTrans (F := F.obj.toFunctor) (G := G.obj.toFunctor) C
      (naturalPhase F.property.1 G.property.1 a).hom := by
  intro X m
  have u : PreservesDagger (actionLeft N X) := actionLeft_preservesDagger X
  have e : dagger (μₗ F.obj.toFunctor X m) ≫ X ⊴ₗ a.hom.app m =
      a.hom.app (X ⊙ₗ m) ≫ dagger (μₗ G.obj.toFunctor X m) := by
    rw [show dagger (μₗ F.obj.toFunctor X m) = δₗ F.obj.toFunctor X m from F.property.2 X m,
        show dagger (μₗ G.obj.toFunctor X m) = δₗ G.obj.toFunctor X m from G.property.2 X m]
    exact (IsModuleNatTrans.iff_oplax C _).mp h X m
  have k := phase_natural (e := (actionLeft N X).mapIso (a.app m)) (d := a.app (X ⊙ₗ m))
    (i := μₗ F.obj.toFunctor X m) (j := μₗ G.obj.toFunctor X m) (h X m) e
  rw [← map_phase u] at k
  exact k

/-- An arbitrary module isomorphism has an equivariant unitary factor. -/
def modulePhase (a : F.obj ≅ G.obj) : F ≅ G :=
  let e := ModuleFunctor.forget.mapIso a
  let p := naturalPhase F.property.1 G.property.1 e
  have h := phase_equivariant (F := F) (G := G) e a.hom.comm
  ObjectProperty.isoMk _ (ModuleFunctor.isoMk p h (IsModuleNatTrans.inv p h))

theorem modulePhase_unitary (a : F.obj ≅ G.obj) : IsUnitaryIso (modulePhase (F := F) (G := G) a) :=
  ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (NatTrans.ext (funext fun m => phase_unitary ((ModuleFunctor.forget.mapIso a).app m))))


/-- Uniqueness of the equivariant polar factor. If the given isomorphism
is followed by the inverse of this factor, the result is an equivariant
automorphism with positive components. -/
theorem existsUnique_unitary_factor (a : F ≅ G) :
    ∃! u : F ≅ G, IsUnitaryIso u ∧
      ∀ m : M, Positive (a.hom.hom.hom.app m ≫ u.inv.hom.hom.app m) := by
  let b := (unitaryFunctor C M N).ι.mapIso a
  let f := ModuleFunctor.forget.mapIso b
  refine ⟨modulePhase (F := F) (G := G) b, ⟨modulePhase_unitary b, fun m => ?_⟩, ?_⟩
  · change Positive ((f.app m).hom ≫ (phase (f.app m)).inv)
    rw [phase_cancel]
    exact modulus_positive _
  rintro u ⟨hu, hp⟩
  let v := ModuleFunctor.forget.mapIso ((unitaryFunctor C M N).ι.mapIso u)
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  refine NatTrans.ext (funext fun m => ?_)
  have hv : IsUnitaryIso (v.app m) := by
    unfold IsUnitaryIso at hu ⊢
    exact congrArg (fun t : G ⟶ F => t.hom.hom.app m) hu
  exact (polar_unique (f.app m) (v.app m) hv (hp m)).symm

/-- Passing to unitary transformations does not identify any new objects
of the unitary functor category. -/
theorem iso_iff_unitary : Nonempty (F.obj ≅ G.obj) ↔ ∃ a : F ≅ G, IsUnitaryIso a := by
  constructor
  · rintro ⟨a⟩
    exact ⟨_, modulePhase_unitary a⟩
  · rintro ⟨a, _⟩
    exact ⟨(unitaryFunctor C M N).ι.mapIso a⟩

end CatLib.Unitary.Modules
