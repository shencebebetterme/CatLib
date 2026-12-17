/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:40:54 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.Transport

/-! # Transport of the associator diagram (EGNO (5.20)) -/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory Limits MonoidalCategory Functor.Monoidal Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable {k : Type w} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [Abelian C] [Linear k C] [Abelian D] [Linear k D]
    {F : C ⥤ ModuleCat.{w} k} {G : D ⥤ ModuleCat.{w} k}
    (J : QuasiFiberStructure k F) (K : QuasiFiberStructure k G)
    (E : C ≌ D) [E.functor.Monoidal]
    (i : F ≅ E.functor ⋙ G)

local notation "U" => E.functor

/-- The square for a natural isomorphism of the underlying functors, after
matching their tensor comparisons by a twist. -/
def TensorCompatible : Prop :=
  ∀ X Y, (J.tensorIso.app (X, Y)).hom ≫ i.hom.app (X ⊗ Y) =
    (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (K.tensorIso.app ((U).obj X, (U).obj Y)).hom ≫ G.map (μ U X Y)

variable {J K E i} (h : TensorCompatible J K E i)
include h

@[reassoc]
theorem TensorCompatible.left (X Y Z : C) :
    (quasiLeftTriple k F J X Y Z).hom ≫ i.hom.app ((X ⊗ Y) ⊗ Z) =
      ((i.hom.app X ⊗ₘ i.hom.app Y) ⊗ₘ i.hom.app Z) ≫
      (quasiLeftTriple k G K ((U).obj X) ((U).obj Y) ((U).obj Z)).hom ≫
      G.map (μ U X Y ▷ (U).obj Z) ≫ G.map (μ U (X ⊗ Y) Z) := by
  simp only [quasiLeftTriple, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [h _ _, whiskerRight_comp_tensorHom_assoc, h _ _, ← tensorHom_comp_whiskerRight_assoc,
    comp_whiskerRight, Category.assoc]
  have hn := quasiTensorIso_naturality k G K (μ U X Y) (𝟙 ((U).obj Z))
  rw [G.map_id, tensorHom_id, tensorHom_id] at hn
  simp only [Functor.comp_obj]
  rw [reassoc_of% hn]

@[reassoc]
theorem TensorCompatible.right (X Y Z : C) :
    (quasiRightTriple k F J X Y Z).hom ≫ i.hom.app (X ⊗ (Y ⊗ Z)) =
      (i.hom.app X ⊗ₘ (i.hom.app Y ⊗ₘ i.hom.app Z)) ≫
      (quasiRightTriple k G K ((U).obj X) ((U).obj Y) ((U).obj Z)).hom ≫
      G.map ((U).obj X ◁ μ U Y Z) ≫ G.map (μ U X (Y ⊗ Z)) := by
  simp only [quasiRightTriple, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [h _ _, whiskerLeft_comp_tensorHom_assoc, h _ _, ← tensorHom_comp_whiskerLeft_assoc,
    whiskerLeft_comp, Category.assoc]
  have hn := quasiTensorIso_naturality k G K (𝟙 ((U).obj X)) (μ U Y Z)
  rw [G.map_id, id_tensorHom, id_tensorHom] at hn
  simp only [Functor.comp_obj]
  rw [reassoc_of% hn]

/-- The top of (5.20) is carried to the top of the new diagram. Only the
equivalence between the source categories needs monoidal coherence. -/
theorem TensorCompatible.associator (X Y Z : C) :
    (quasiAssociatorIso k F J X Y Z).hom ≫
        (i.hom.app X ⊗ₘ (i.hom.app Y ⊗ₘ i.hom.app Z)) =
      (i.hom.app X ⊗ₘ (i.hom.app Y ⊗ₘ i.hom.app Z)) ≫
        (quasiAssociatorIso k G K ((U).obj X) ((U).obj Y) ((U).obj Z)).hom := by
  apply (cancel_mono (quasiRightTriple k G K ((U).obj X) ((U).obj Y) ((U).obj Z)).hom).mp
  apply (cancel_mono (G.map ((U).obj X ◁ μ U Y Z))).mp
  apply (cancel_mono (G.map (μ U X (Y ⊗ Z)))).mp
  simp only [Category.assoc]
  rw [← h.right X Y Z, quasiAssociatorIso_compare_assoc, i.hom.naturality,
    h.left_assoc, quasiAssociatorIso_compare_assoc]
  rw [← associator_inv_naturality_assoc (i.hom.app X) (i.hom.app Y) (i.hom.app Z)]
  simp only [Functor.comp_obj, Functor.comp_map, ← G.map_comp, Functor.LaxMonoidal.associativity]

end CatLib.FiberEnd
