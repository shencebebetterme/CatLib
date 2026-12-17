/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:46:42 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.Pairing
public import CatLib.HopfAlgebra.Quantum.FiberGauge

/-! # The duality triangles on the fibers (EGNO 5.13.1)

The associativity map on the fibers is the vector-space associator
followed by Φ. Both triangles then follow from (5.20) and the triangles
in the source category.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [RightRigidCategory C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)

variable (hJ : J.IsNormalized)
include hJ

/-- The first triangle (2.43), before writing the associator in tensor coordinates. -/
theorem quasiEvaluation_coevaluation (X : C) :
    quasiCoevaluation k F J X ▷ F.obj X ≫ (α_ _ _ _).hom ≫
      (quasiAssociatorIso k F J X (Xᘁ) X).hom ≫ F.obj X ◁ quasiEvaluation k F J X =
        (λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv := by
  have hc := quasiTensorIso_naturality k F J (η_ X (Xᘁ)) (𝟙 X)
  have he := quasiTensorIso_naturality k F J (𝟙 X) (ε_ X (Xᘁ))
  rw [F.map_id, tensorHom_id, tensorHom_id] at hc
  rw [F.map_id, id_tensorHom, id_tensorHom] at he
  have endMap : F.obj X ◁ quasiEvaluation k F J X ≫ (ρ_ (F.obj X)).hom =
      (quasiRightTriple k F J X (Xᘁ) X).hom ≫ F.map (X ◁ ε_ X (Xᘁ)) ≫ F.map (ρ_ X).hom := by
    rw [← hJ.2 X]
    simp only [quasiEvaluation, quasiRightTriple, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]
    erw [reassoc_of% he]
  apply (cancel_mono (ρ_ (F.obj X)).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [endMap, quasiAssociatorIso_compare_assoc, Iso.hom_inv_id_assoc]
  simp only [quasiLeftTriple, quasiCoevaluation, Iso.trans_hom, whiskerRightIso_hom,
    comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [reassoc_of% hc, ← F.map_comp, ← F.map_comp, ← F.map_comp,
    ExactPairing.evaluation_coevaluation_assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact hJ.1 X

/-- The opposite triangle (2.44) uses Φ⁻¹. -/
theorem quasiCoevaluation_evaluation (X : C) :
    F.obj (Xᘁ) ◁ quasiCoevaluation k F J X ≫ (quasiAssociatorIso k F J (Xᘁ) X (Xᘁ)).inv ≫
      (α_ _ _ _).inv ≫ quasiEvaluation k F J X ▷ F.obj (Xᘁ) =
        (ρ_ (F.obj (Xᘁ))).hom ≫ (λ_ (F.obj (Xᘁ))).inv := by
  have hc := quasiTensorIso_naturality k F J (𝟙 (Xᘁ)) (η_ X (Xᘁ))
  have he := quasiTensorIso_naturality k F J (ε_ X (Xᘁ)) (𝟙 (Xᘁ))
  rw [F.map_id, id_tensorHom, id_tensorHom] at hc
  rw [F.map_id, tensorHom_id, tensorHom_id] at he
  have endMap : quasiEvaluation k F J X ▷ F.obj (Xᘁ) ≫ (λ_ (F.obj (Xᘁ))).hom =
      (quasiLeftTriple k F J (Xᘁ) X (Xᘁ)).hom ≫ F.map (ε_ X (Xᘁ) ▷ (Xᘁ)) ≫
        F.map (λ_ (Xᘁ)).hom := by
    rw [← hJ.1 (Xᘁ)]
    simp only [quasiEvaluation, quasiLeftTriple, Iso.trans_hom, whiskerRightIso_hom,
      comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
    erw [reassoc_of% he]
  apply (cancel_mono (λ_ (F.obj (Xᘁ))).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [endMap]
  simp only [quasiAssociatorIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  simp only [quasiRightTriple, quasiCoevaluation, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% hc, ← F.map_comp, ← F.map_comp, ← F.map_comp,
    ExactPairing.coevaluation_evaluation_assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact hJ.2 (Xᘁ)

end CatLib.FiberEnd
