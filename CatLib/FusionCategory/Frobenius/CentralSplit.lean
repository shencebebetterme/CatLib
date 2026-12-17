/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:57:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralTensor

/-! # Integral splittings of the exterior tensor comparison -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralLift
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D E R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} R]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E] [FusionCategory ℂ R]
    (S : DeligneTensorProduct.{0,1} ℂ D Dᴹᵒᵖ R)
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)
    (e : D ≌ Center C) [e.functor.Linear ℂ]
    {I H : Type} {L : I → D} (P : FusionTree.Presentations ℂ (FusionTree.Exterior.line S L))
open FusionTree FusionTree.Exterior
variable [S.tensor.obj.Monoidal]
    {p : PivotalStructure D} {δ : ℂ} {ar : H → Arrow L} {w : AbsoluteValue ℂ ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)
open Functor.LaxMonoidal Functor.Monoidal
variable [e.functor.Monoidal] [e.inverse.Monoidal] [e.counit.IsMonoidal]
    [T.tensor.obj.Monoidal] {A B Z U : Center C}
    (x : SumFrame L (e.inverse.obj A)) (y : SumFrame L (e.inverse.obj B))
    (z : SumFrame L (e.inverse.obj Z)) (u : SumFrame L (e.inverse.obj U))

open SumFrame
local notation "G" => ExteriorFunctor.functor S T (base e)
local notation "Δ" => Functor.OplaxMonoidal.δ

def splitMap (A B Z U : Center C) :=
  exteriorMap S (Δ e.inverse A Z) (Δ e.inverse U B) ≫
    Δ S.tensor.obj (e.inverse.obj A,mop (e.inverse.obj B)) (e.inverse.obj Z,mop (e.inverse.obj U))

omit [e.counit.IsMonoidal] [e.functor.Linear ℂ] [e.functor.Monoidal] in
theorem split_tensor (A B Z U : Center C) :
    splitMap S e A B Z U ≫ tensorMap S e A B Z U = 𝟙 _ := by
  rw [splitMap,tensorMap,Category.assoc,δ_μ_assoc,exteriorMap_comp,δ_μ,δ_μ,exteriorMap_id]

include h in
omit [e.counit.IsMonoidal] [e.functor.Linear ℂ] [e.functor.Monoidal] in
theorem split_le :
    SumFrame.norm (product e.inverse x y) (tensor x y) l w (Δ e.inverse A B) ≤ 1 := by
  rw [product,norm_first,μIso_hom,μ_δ]
  exact identity (tensor x y) h

include h hw hp in
omit [e.counit.IsMonoidal] [e.functor.Linear ℂ] [e.functor.Monoidal] in
theorem splitMap_le :
    SumFrame.norm (sums S (product e.inverse x z) (product e.inverse u y))
      (tensor (sums S x y) (sums S z u))
      (lattice S l) w (splitMap S e A B Z U) ≤ 1 :=
  (SumFrame.comp _ (sums S (tensor x z) (tensor u y)) _
    (Exterior.word_lattice S hp hw h) hw _ _).trans
    (mul_le_one' ((sums_le S (product e.inverse x z) (tensor x z) (product e.inverse u y)
        (tensor u y) l w (Δ e.inverse A Z) (Δ e.inverse U B)).trans
          (mul_le_one' (split_le e h x z) (split_le e h u y))) (sums_split S x y z u h hp hw))

theorem good_split :
    SourceMark.Good (CentralLift.norm S P hp hw hz hd h)
      (mark S T e P (product e.inverse x z) (product e.inverse u y))
      ((mark S T e P x y).tensor (mark S T e P z u))
      (Δ T.tensor.obj (A.1,mop B.1) (Z.1,mop U.1)) := by
  let g : (mark S T e P (product e.inverse x z) (product e.inverse u y)).src ⟶
      (mark S T e P x y).src ⊗ (mark S T e P z u).src :=
    InducedCategory.homMk (splitMap S e A B Z U)
  refine ⟨g,splitMap_le S e hp hw h x y z u,?_⟩
  let X := (e.inverse.obj A,mop (e.inverse.obj B))
  let Y := (e.inverse.obj Z,mop (e.inverse.obj U))
  apply (cancel_mono (μ T.tensor.obj (A.1,mop B.1) (Z.1,mop U.1))).mp
  simp only [SourceMark.tensor,Iso.trans_hom,Iso.symm_hom,μIso_inv,tensorIso_hom,
    Category.assoc,δ_μ]
  erw [Category.comp_id]
  change (G).map (splitMap S e A B Z U) ≫ ((G).map (𝟙 _) ≫
      Δ (G) (S.tensor.obj.obj X) (S.tensor.obj.obj Y)) ≫
      ((image S T e P x y).hom ⊗ₘ (image S T e P z u).hom) ≫ _ = _
  rw [CategoryTheory.Functor.map_id,Category.id_comp,← tensorMap_image S T e P x y z u]
  erw [δ_μ_assoc,← Category.assoc,← CategoryTheory.Functor.map_comp,split_tensor,
    CategoryTheory.Functor.map_id,Category.id_comp]
  rfl

end CatLib.Frobenius.CentralLift
