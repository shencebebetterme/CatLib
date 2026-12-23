/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:24:37 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.CenterComparisonRepresentation
public import CatLib.TensorCategory.Equivariantization.OrbitMonad
public import CatLib.TensorCategory.Center.Dominance

/-! # Forgetting a half-braiding commutes with equivariant induction -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.CenterAction
open CategoryTheory Limits CategoricalGroupAction MonoidalCategory FusionCenter
open scoped CenterAction
attribute [local instance] Abelian.hasFiniteBiproducts preservesBiproduct_of_preservesProduct
  centerRigid
set_option backward.isDefEq.respectTransparency false
universe u

variable (G : Type) [Group G] [Finite G] (D : Type*) [Category* D]
    [Abelian D] [MonoidalCategory D] [RigidCategory D] [MonoidalPreadditive D]
    [CategoricalGroupAction G D] [MonoidalGroupAction G D]

local notation "U" => Center.forget D

/-- The map out of the orbit sum induced by the identity column. -/
def inductionIso (Z : Center D) :
    (induction G D).obj Z.1 ≅ carrier ((induction G (Center D)).obj Z) := by
  let Y := carrier ((induction G (Center D)).obj Z)
  let f := inductionDesc (Y := Y) ((U).map (inductionι G Z))
  have eq : f.hom = ((U).mapBiproduct (orbit G Z)).inv := by
    apply biproduct.hom_ext'
    intro g
    dsimp only [f,inductionDesc]
    rw [biproduct.ι_desc,Functor.mapBiproduct_inv,biproduct.ι_desc]
    exact congrArg Center.Hom.f (map_inductionι Z g)
  have : IsIso ((forget G D).map f) := by change IsIso f.hom; rw [eq]; infer_instance
  let := isIso_of_reflects_iso f (forget G D)
  exact asIso f

section Dominance
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]

include k in
theorem center_dominant : DominantBySubobjects (Center.forget C) := by
  let := CentralEnd.finiteTensor k C
  exact (DominantBySubobjects.iff_dominant k).mpr (CentralEnd.dominant_forget k)

include k in
/-- Every equivariant object embeds in the carrier of an equivariant
central object, even if the group order vanishes in the field. -/
theorem carrier_dominant :
    DominantBySubobjects (comparison G C ⋙ Center.forget (EquivariantObject G C)) := by
  intro X
  obtain ⟨Z,i,m⟩ := center_dominant k X.obj
  let f := inductionLift (Y := X) i
  have : Mono ((forget G C).map f) := mono_of_mono_fac (inductionLift_π (Y := X) i)
  have : Mono f := (forget G C).mono_of_mono_map inferInstance
  exact ⟨(induction G (Center C)).obj Z,f ≫ (inductionIso G C Z).hom,inferInstance⟩
end Dominance

end CatLib.EquivariantObject.CenterAction
