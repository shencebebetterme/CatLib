/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:12:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorCover
public import CatLib.FusionCategory.Frobenius.ChangeCrossing

/-! # Integral transfer of a crossing between pure marked pairs -/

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
variable [T.tensor.obj.Monoidal] [e.functor.Monoidal]
    (i j : FusionTree I × FusionTree I)

local notation "G" => ExteriorFunctor.functor S T (base e)
local notation "F" => CategoryTheory.Functor.prod (base e) (reversedFunctor (base e))
local notation "Δ" => Functor.OplaxMonoidal.δ

abbrev pairAt (L : I → D) (i : FusionTree I × FusionTree I) :=
  (i.1.obj L,mop (i.2.obj L))

def swapMap (f : i.1.obj L ⊗ j.1.obj L ⟶ j.1.obj L ⊗ i.1.obj L)
    (g : j.2.obj L ⊗ i.2.obj L ⟶ i.2.obj L ⊗ j.2.obj L) :=
  μ S.tensor.obj (pairAt L i) (pairAt L j) ≫ S.tensor.obj.map (f ×ₘ g.mop) ≫
    Δ S.tensor.obj (pairAt L j) (pairAt L i)

open SumFrame
theorem swap_le (f : i.1.obj L ⊗ j.1.obj L ⟶ j.1.obj L ⊗ i.1.obj L)
    (g : j.2.obj L ⊗ i.2.obj L ⟶ i.2.obj L ⊗ j.2.obj L)
    (hf : l.sizes w (node i.1 j.1) (node j.1 i.1) f ≤ 1)
    (hg : l.sizes w (node j.2 i.2) (node i.2 j.2) g ≤ 1) :
    SumFrame.norm (tensor (one (line S L) (leaf i)) (one (line S L) (leaf j)))
      (tensor (one (line S L) (leaf j)) (one (line S L) (leaf i)))
      (lattice S l) w (swapMap S i j f g) ≤ 1 := by
  have tt (i j : FusionTree I × FusionTree I) :
      tensor (one (k := ℂ) (line S L) (leaf i)) (one (line S L) (leaf j)) =
        one (line S L) (node (leaf i) (leaf j)) := by
    simp only [SumFrame.tensor,SumFrame.one,id_tensorHom_id]
  rw [tt,tt,one_norm,size]
  let a := layout S L (node (leaf i) (leaf j))
  let b := layout S L (node (leaf j) (leaf i))
  have eq : a.map b f g = swapMap S i j f g := by
    simp only [a,b,Box.map,layout,Box.tensor,Iso.trans_inv,Iso.trans_hom,Iso.symm_inv,Iso.symm_hom,
      μIso_hom,μIso_inv,tensorIso_hom,tensorIso_inv,Iso.refl_hom,Iso.refl_inv,id_tensorHom_id,
      Category.comp_id]
    erw [id_tensorHom_id,Category.id_comp]
    rfl
  rw [← eq]
  exact (a.map_le b l w f g).trans (mul_le_one' hf hg)

theorem swap_good (f : i.1.obj L ⊗ j.1.obj L ⟶ j.1.obj L ⊗ i.1.obj L)
    (g : j.2.obj L ⊗ i.2.obj L ⟶ i.2.obj L ⊗ j.2.obj L)
    (hf : l.sizes w (node i.1 j.1) (node j.1 i.1) f ≤ 1)
    (hg : l.sizes w (node j.2 i.2) (node i.2 j.2) g ≤ 1)
    (u : (F).obj (pairAt L i) ⊗ (F).obj (pairAt L j) ⟶
      (F).obj (pairAt L j) ⊗ (F).obj (pairAt L i))
    (v : pureObj T e L i ⊗ pureObj T e L j ⟶ pureObj T e L j ⊗ pureObj T e L i)
    (hu : μ (F) (pairAt L i) (pairAt L j) ≫ (F).map (f ×ₘ g.mop) =
      u ≫ μ (F) (pairAt L j) (pairAt L i))
    (hv : μ T.tensor.obj ((F).obj (pairAt L i)) ((F).obj (pairAt L j)) ≫ T.tensor.obj.map u =
      v ≫ μ T.tensor.obj ((F).obj (pairAt L j)) ((F).obj (pairAt L i))) :
    SourceMark.Good (CentralLift.norm S P hp hw hz hd h)
      ((pureMark S T e P i).tensor (pureMark S T e P j))
      ((pureMark S T e P j).tensor (pureMark S T e P i)) v := by
  let x := (pureMark S T e P i).src
  let y := (pureMark S T e P j).src
  let a : x ⊗ y ⟶ y ⊗ x := InducedCategory.homMk (swapMap S i j f g)
  refine ⟨a,swap_le S i j f g hf hg,?_⟩
  apply (cancel_epi (μ (forget S T e P) x y)).mp
  simp only [SourceMark.tensor,Iso.trans_hom,Iso.symm_hom,μIso_inv,tensorIso_hom,Category.assoc]
  erw [μ_δ_assoc]
  change (μ (G) (P.eval.obj x) (P.eval.obj y) ≫ (G).map (𝟙 _)) ≫
    (G).map (swapMap S i j f g) ≫ ((G).map (𝟙 _) ≫ Δ (G) (P.eval.obj y) (P.eval.obj x)) ≫ _ = _
  rw [CategoryTheory.Functor.map_id,Category.comp_id,CategoryTheory.Functor.map_id,Category.id_comp]
  exact ExteriorFunctor.transfer S.tensor.obj T.tensor.obj (F) (G)
    (ExteriorFunctor.compare S T (base e)) (X := pairAt L i) (Y := pairAt L j)
      (U := pairAt L j) (V := pairAt L i) (f ×ₘ g.mop) u v hu hv

end CatLib.Frobenius.CentralLift
