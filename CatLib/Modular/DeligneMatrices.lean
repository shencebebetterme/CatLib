/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:20:15 +08:00
-/
module

public import CatLib.TensorCategory.DeligneGaussSum.Properties
public import CatLib.TensorCategory.Premodular
public import CatLib.FusionCategory.Deligne.ModelRibbon
import CatLib.CategoryTheory.Monoidal.Centralizer.Image

/-! # Hopf links on a Deligne product

An exterior product preserving the braidings and twists carries every
pair of double braidings to the ambient double braiding. On simple
classes this gives the entrywise Kronecker product formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.IsDeligneProduct
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
universe v
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {k : Type*} [Field k] [IsAlgClosed k] {C D E : Type*}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D] [BraidedFusionCategory k E]
    {F : C × D ⥤ E} [F.Monoidal]
    (hF : IsDeligneProduct k F) (hb : IsProdBraided F)
    {r : RibbonStructure C} {s : RibbonStructure D} {t : RibbonStructure E}
    (hθ : IsProdTwist F r.θ s.θ t.θ)

attribute [local instance] AdmitsFusion.ofExisting productBraiding

theorem simpleEquiv_unit :
    hF.simpleEquiv (fusionUnitClass k, fusionUnitClass k) = fusionUnitClass k := by
  let e : F.obj ((fusionUnitClass (C := C) k).rep, (fusionUnitClass (C := D) k).rep) ≅
      (𝟙_ E) :=
    F.mapIso ((fusionUnitClassRepIso k).prod (fusionUnitClassRepIso k)) ≪≫
      (Functor.Monoidal.εIso F).symm
  exact SimpleClass.eq_of_iso (hF.simpleEquivRepIso _ ≪≫ e ≪≫ (fusionUnitClassRepIso k).symm)

include hb hθ in
/-- The S-matrix of a product, in the order supplied by the exterior functor. -/
theorem sMatrix_simpleEquiv (i a : SimpleClass C) (j b : SimpleClass D) :
    t.sMatrix k (hF.simpleEquiv (i,j)) (hF.simpleEquiv (a,b)) =
      r.sMatrix k i a * s.sMatrix k j b := by
  let := hb.braided
  let X := (i.rep,j.rep)
  let Y := (a.rep,b.rep)
  have tr := ribbonTrace_conj t.θ (Functor.Monoidal.μIso F X Y)
    ((β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom)
  rw [Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom, ← map_doubleBraiding F X Y] at tr
  have p := ribbonTrace_map_prod F hb r.θ s.θ t.θ hθ
    ((β_ i.rep a.rep).hom ≫ (β_ a.rep i.rep).hom)
    ((β_ j.rep b.rep).hom ≫ (β_ b.rep j.rep).hom)
  have m : sPairing t.θ (F.obj X) (F.obj Y) =
      ε F ≫ F.map (Prod.mkHom (sPairing r.θ i.rep a.rep) (sPairing s.θ j.rep b.rep)) ≫ η F :=
    tr.symm.trans p
  unfold RibbonStructure.sMatrix sMatrix
  conv_lhs => rw [sPairing_congr t.θ (hF.simpleEquivRepIso (i,j)) (hF.simpleEquivRepIso (a,b)),
    m, ← endScalar_smul_id_eq (AdmitsTensor.unit_scalars (k := k)) (sPairing r.θ i.rep a.rep),
    ← endScalar_smul_id_eq (AdmitsTensor.unit_scalars (k := k)) (sPairing s.θ j.rep b.rep),
    hF.isBilinear.map_smul_id_smul_id, Linear.smul_comp, Linear.comp_smul]
  have h : ε F ≫ 𝟙 (F.obj (𝟙_ C, 𝟙_ D)) ≫ η F = 𝟙 (𝟙_ E) :=
    (congrArg (ε F ≫ ·) (Category.id_comp (η F))).trans (Functor.Monoidal.ε_η F)
  rw [h]
  exact endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap
    (AdmitsTensor.unit_scalars (k := k))) _

end CatLib.TensorCategory.IsDeligneProduct
