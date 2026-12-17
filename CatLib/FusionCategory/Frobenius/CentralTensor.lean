/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:53:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralComparison

/-! # Integral products of arbitrary pairs of center presentations -/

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

include h in
omit [e.counit.IsMonoidal] [e.functor.Linear ℂ] [e.functor.Monoidal] in
theorem tensorator_le :
    SumFrame.norm (tensor x y) (product e.inverse x y) l w (μ e.inverse A B) ≤ 1 := by
  rw [product,norm_second,μIso_inv,μ_δ]
  exact identity (tensor x y) h

include h hw hp in
omit [e.counit.IsMonoidal] [e.functor.Linear ℂ] [e.functor.Monoidal] in
theorem tensorMap_le :
    SumFrame.norm (tensor (sums S x y) (sums S z u))
      (sums S (product e.inverse x z) (product e.inverse u y))
      (lattice S l) w (tensorMap S e A B Z U) ≤ 1 :=
  (SumFrame.comp _ (sums S (tensor x z) (tensor u y)) _
    (Exterior.word_lattice S hp hw h) hw _ _).trans
    (mul_le_one' (sums_tensor S x y z u h hp hw)
      ((sums_le S (tensor x z) (product e.inverse x z) (tensor u y) (product e.inverse u y)
        l w (μ e.inverse A Z) (μ e.inverse U B)).trans
          (mul_le_one' (tensorator_le e h x z) (tensorator_le e h u y))))

theorem good_tensor :
    SourceMark.Good (CentralLift.norm S P hp hw hz hd h)
      ((mark S T e P x y).tensor (mark S T e P z u))
      (mark S T e P (product e.inverse x z) (product e.inverse u y))
      (μ T.tensor.obj (A.1,mop B.1) (Z.1,mop U.1)) := by
  let g : (mark S T e P x y).src ⊗ (mark S T e P z u).src ⟶
      (mark S T e P (product e.inverse x z) (product e.inverse u y)).src :=
    InducedCategory.homMk (tensorMap S e A B Z U)
  refine ⟨g,tensorMap_le S e hp hw h x y z u,?_⟩
  let X := (mark S T e P x y).src
  let Y := (mark S T e P z u).src
  apply (cancel_epi (μ (forget S T e P) X Y)).mp
  simp only [SourceMark.tensor,Iso.trans_hom,Iso.symm_hom,μIso_inv,tensorIso_hom,
    Category.assoc]
  erw [μ_δ_assoc]
  change (μ (G) (P.eval.obj X) (P.eval.obj Y) ≫ (G).map (𝟙 _)) ≫ _ = _
  rw [CategoryTheory.Functor.map_id,Category.comp_id]
  exact tensorMap_image S T e P x y z u

end CatLib.Frobenius.CentralLift
