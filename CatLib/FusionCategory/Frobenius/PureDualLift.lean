/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:21:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PureDualBounds
public import CatLib.FusionCategory.Frobenius.ChangeDuality

/-! # Transport of duality maps on pure summands -/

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

open Functor.LaxMonoidal Functor.Monoidal SumFrame
variable {u : FusionTree I} (v : u.obj L ≅ 𝟙_ D)
    (i j : FusionTree I × FusionTree I)

local notation "Δ" => Functor.OplaxMonoidal.δ
local notation "H₀" => Functor.OplaxMonoidal.η
variable [T.tensor.obj.Monoidal] [e.functor.Monoidal]
    (hv : P.frame (𝟙_ R) = SumFrame.unit (unitIso S v))
local notation "G" => ExteriorFunctor.functor S T (base e)
local notation "Fc" => CategoryTheory.Functor.prod (base e) (reversedFunctor (base e))
local notation "nn" => CentralLift.norm S P hp hw hz hd h

include hv

theorem pure_cup (f : 𝟙_ D ⟶ i.1.obj L ⊗ j.1.obj L)
    (g : 𝟙_ D ⟶ j.2.obj L ⊗ i.2.obj L)
    (hf : l.sizes w u (node i.1 j.1) (v.hom ≫ f) ≤ 1)
    (hg : l.sizes w u (node j.2 i.2) (v.hom ≫ g) ≤ 1) :
    SourceMark.Good nn (SourceMark.one (forget S T e P))
      ((pureMark S T e P i).tensor (pureMark S T e P j))
      (ε T.tensor.obj ≫ T.tensor.obj.map (ε (Fc) ≫ (Fc).map (f ×ₘ g.mop) ≫
        Δ (Fc) (pairAt L i) (pairAt L j)) ≫
          Δ T.tensor.obj ((Fc).obj (pairAt L i)) ((Fc).obj (pairAt L j))) := by
  let x := (pureMark S T e P i).src
  let y := (pureMark S T e P j).src
  let m := ε S.tensor.obj ≫ S.tensor.obj.map (f ×ₘ g.mop) ≫ Δ S.tensor.obj (pairAt L i) (pairAt L j)
  refine ⟨(InducedCategory.homMk m : 𝟙_ P.Obj ⟶ x ⊗ y),?_,?_⟩
  · change SumFrame.norm (P.frame (𝟙_ R)) (tensor (P.layout x) (P.layout y)) (lattice S l) w m ≤ 1
    rw [hv]
    exact pure_cup_le S v i j f g hf hg
  · apply (cancel_epi (ε (forget S T e P))).mp
    simp only [SourceMark.tensor,SourceMark.one,Iso.trans_hom,Iso.symm_hom,
      μIso_inv,εIso_inv,tensorIso_hom,ε_η_assoc]
    change (ε (G) ≫ (G).map (𝟙 _)) ≫ (G).map m ≫
      ((G).map (𝟙 _) ≫ Δ (G) (P.eval.obj x) (P.eval.obj y)) ≫ _ = _
    rw [CategoryTheory.Functor.map_id,Category.comp_id,CategoryTheory.Functor.map_id,Category.id_comp]
    exact ExteriorFunctor.transfer_cup S.tensor.obj T.tensor.obj (Fc) (G)
      (ExteriorFunctor.compare S T (base e)) (X := pairAt L i) (Y := pairAt L j) (f ×ₘ g.mop)

theorem pure_cap (f : i.1.obj L ⊗ j.1.obj L ⟶ 𝟙_ D)
    (g : j.2.obj L ⊗ i.2.obj L ⟶ 𝟙_ D)
    (hf : l.sizes w (node i.1 j.1) u (f ≫ v.inv) ≤ 1)
    (hg : l.sizes w (node j.2 i.2) u (g ≫ v.inv) ≤ 1) :
    SourceMark.Good nn ((pureMark S T e P i).tensor (pureMark S T e P j))
      (SourceMark.one (forget S T e P))
      (μ T.tensor.obj ((Fc).obj (pairAt L i)) ((Fc).obj (pairAt L j)) ≫
        T.tensor.obj.map (μ (Fc) (pairAt L i) (pairAt L j) ≫ (Fc).map (f ×ₘ g.mop) ≫
          H₀ (Fc)) ≫ H₀ T.tensor.obj) := by
  let x := (pureMark S T e P i).src
  let y := (pureMark S T e P j).src
  let m := μ S.tensor.obj (pairAt L i) (pairAt L j) ≫ S.tensor.obj.map (f ×ₘ g.mop) ≫ H₀ S.tensor.obj
  refine ⟨(InducedCategory.homMk m : x ⊗ y ⟶ 𝟙_ P.Obj),?_,?_⟩
  · change SumFrame.norm (tensor (P.layout x) (P.layout y)) (P.frame (𝟙_ R)) (lattice S l) w m ≤ 1
    rw [hv]
    exact pure_cap_le S v i j f g hf hg
  · apply (cancel_epi (μ (forget S T e P) x y)).mp
    simp only [SourceMark.tensor,SourceMark.one,Iso.trans_hom,Iso.symm_hom,
      μIso_inv,εIso_inv,tensorIso_hom,Category.assoc]
    erw [μ_δ_assoc]
    change (μ (G) (P.eval.obj x) (P.eval.obj y) ≫ (G).map (𝟙 _)) ≫ (G).map m ≫
      (G).map (𝟙 _) ≫ H₀ (G) = _
    rw [CategoryTheory.Functor.map_id,Category.comp_id,CategoryTheory.Functor.map_id,Category.id_comp]
    exact ExteriorFunctor.transfer_cap S.tensor.obj T.tensor.obj (Fc) (G)
      (ExteriorFunctor.compare S T (base e)) (X := pairAt L i) (Y := pairAt L j) (f ×ₘ g.mop)

end CatLib.Frobenius.CentralLift
