/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:28:15 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Dimension
public import CatLib.Modular.PositiveTwist
public import CatLib.TensorCategory.Equivalence.Ribbon
public import CatLib.FusionCategory.Witt.CenterPositivity

/-! # The positive ribbon on a braided equivariantization

Braided autoequivalences preserve a positive twist. The twist therefore
commutes with every equivariant structure map. The faithful forgetful
functor reflects the ribbon identities and preserves both the dimensions
and the twists on the induced objects. -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter Limits CategoricalGroupAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1050000

namespace FusionCenter
variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D] {r : RibbonStructure C} {s : RibbonStructure D}

/-- Positivity descends along a faithful linear braided functor that carries
the specified twists to each other. The image of a simple need not be simple. -/
theorem PositiveRibbon.of_preservesTwist (hs : PositiveRibbon s)
    (F : C ⥤ D) [F.Additive] [F.Linear ℂ] [F.Braided] [F.Faithful]
    (h : TensorCategory.PreservesTwist F r.θ s.θ) : PositiveRibbon r := by
  intro i
  have d := hs.dimension_eq_fpDim (F.obj i.rep)
  rw [← ribbonScalarDim_eq_trace, fusionFPDim_map ℂ F
    (fun X Y => (Functor.Monoidal.μIso F X Y).symm) (Functor.Monoidal.εIso F).symm] at d
  unfold TensorCategory.ribbonScalarDim TensorCategory.ribbonDim at d
  rw [← F.map_id,TensorCategory.ribbonTrace_map F h,TensorCategory.endScalar_unit_map] at d
  exact (ribbonScalarDim_rep ℂ r i).symm.trans d

end FusionCenter

namespace EquivariantObject
variable (G : Type*) [Group G] [Fintype G] {C : Type*} [Category* C]
    [BraidedFusionCategory ℂ C] [CategoricalGroupAction G C]
    [TensorGroupAction ℂ G C] [IsBraidedGroupAction G C]
    {r : RibbonStructure C} (hr : PositiveRibbon r)

/-- Give the twist components their equivariance by positivity. -/
def positiveTwist (hr : PositiveRibbon r) : 𝟭 (EquivariantObject G C) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => isoMk (r.θ.app X.obj) (fun g => by
    let := IsBraidedGroupAction.braidedFunctor (C:=C) g
    rw [Iso.app_hom,hr.map_app hr (act C g) (Functor.FullyFaithful.ofFullyFaithful _)]
    exact r.θ.hom.naturality (X.u g).hom)) (fun f => Hom.ext (r.θ.hom.naturality f.hom))

/-- Lift the positive ribbon along the forgetful functor. -/
def inducedRibbon (hr : PositiveRibbon r) : RibbonStructure (EquivariantObject G C) :=
  .ofTwist (positiveTwist G hr)
    (TensorCategory.IsRibbon.of_preservesTwist (forget G C) (θ:=positiveTwist G hr)
      (fun _ => rfl) r.isRibbonTwist)

omit [Fintype G] in
@[simp] theorem forget_inducedRibbon (X : EquivariantObject G C) :
    (forget G C).map ((inducedRibbon G hr).θ.hom.app X) = r.θ.hom.app X.obj := rfl

theorem positive_inducedRibbon :
    letI := BraidedFusionCategory.ofExisting ℂ (EquivariantObject G C)
    PositiveRibbon (inducedRibbon G hr) := by
  let := BraidedFusionCategory.ofExisting ℂ (EquivariantObject G C)
  exact hr.of_preservesTwist (forget G C) (fun _ => rfl)

/-- The twist scalar on an object persists on its entire orbit sum. -/
theorem induction_twist (X : C) {z : ℂ} (h : r.θ.hom.app X = z • 𝟙 X) :
    (inducedRibbon G hr).θ.hom.app ((induction G C).obj X) = z • 𝟙 _ := by
  apply (forget G C).map_injective
  rw [Functor.map_smul,(forget G C).map_id,forget_inducedRibbon]
  change r.θ.hom.app (⨁ orbit G X) = z • 𝟙 (⨁ orbit G X)
  apply biproduct.hom_ext'
  intro g
  let := IsBraidedGroupAction.braidedFunctor (C:=C) g
  have w := r.θ.hom.naturality (biproduct.ι (orbit G X) g)
  change biproduct.ι (orbit G X) g ≫ r.θ.hom.app _ =
    r.θ.hom.app ((act C g).obj X) ≫ biproduct.ι (orbit G X) g at w
  rw [w,← hr.map_app hr (act C g) (Functor.FullyFaithful.ofFullyFaithful _),h]
  change (act C g).map (z • 𝟙 X) ≫ biproduct.ι (orbit G X) g =
    biproduct.ι (orbit G X) g ≫ (z • 𝟙 (⨁ orbit G X))
  rw [Functor.map_smul,(act C g).map_id,Linear.smul_comp,Linear.comp_smul,
    Category.id_comp,Category.comp_id]

end EquivariantObject
end CatLib
