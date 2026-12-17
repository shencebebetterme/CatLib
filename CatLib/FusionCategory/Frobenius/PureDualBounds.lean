/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:20:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PureTransfer
public import CatLib.FusionCategory.Frobenius.ExteriorUnitors
public import CatLib.FusionCategory.Frobenius.PullOperations

/-! # Norms of exterior cups and caps at the specified unit -/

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

omit [S.tensor.obj.Monoidal] in
theorem pure_tensor (i j : FusionTree I × FusionTree I) :
    tensor (one (k := ℂ) (line S L) (leaf i)) (one (line S L) (leaf j)) =
      one (line S L) (node (leaf i) (leaf j)) := by
  simp only [SumFrame.tensor,SumFrame.one,id_tensorHom_id]

theorem pure_cup_le (f : 𝟙_ D ⟶ i.1.obj L ⊗ j.1.obj L)
    (g : 𝟙_ D ⟶ j.2.obj L ⊗ i.2.obj L)
    (hf : l.sizes w u (node i.1 j.1) (v.hom ≫ f) ≤ 1)
    (hg : l.sizes w u (node j.2 i.2) (v.hom ≫ g) ≤ 1) :
    SumFrame.norm (unit (unitIso S v))
      (tensor (one (line S L) (leaf i)) (one (line S L) (leaf j))) (lattice S l) w
      (ε S.tensor.obj ≫ S.tensor.obj.map (f ×ₘ g.mop) ≫
        Δ S.tensor.obj (pairAt L i) (pairAt L j)) ≤ 1 := by
  rw [pure_tensor,unit,norm_first,one_norm,size]
  let a := layout S L (leaf (u,u))
  let b := layout S L (node (leaf i) (leaf j))
  have e : a.map b (v.hom ≫ f) (v.hom ≫ g) = (unitIso S v).hom ≫ ε S.tensor.obj ≫
      S.tensor.obj.map (f ×ₘ g.mop) ≫ Δ S.tensor.obj (pairAt L i) (pairAt L j) := by
    simp only [a,b,Box.map,layout,Box.tensor,unitIso,Iso.trans_hom,Iso.symm_hom,
      μIso_inv,εIso_inv,tensorIso_hom,Iso.refl_inv,Iso.refl_hom,id_tensorHom_id,
      Category.comp_id,Category.assoc,η_ε_assoc,Functor.mapIso_hom,
      ← S.tensor.obj.map_comp_assoc]
    erw [Category.id_comp]
    rfl
  rw [← e]
  exact (a.map_le b l w _ _).trans (mul_le_one' hf hg)

theorem pure_cap_le (f : i.1.obj L ⊗ j.1.obj L ⟶ 𝟙_ D)
    (g : j.2.obj L ⊗ i.2.obj L ⟶ 𝟙_ D)
    (hf : l.sizes w (node i.1 j.1) u (f ≫ v.inv) ≤ 1)
    (hg : l.sizes w (node j.2 i.2) u (g ≫ v.inv) ≤ 1) :
    SumFrame.norm (tensor (one (line S L) (leaf i)) (one (line S L) (leaf j)))
      (unit (unitIso S v)) (lattice S l) w
      (μ S.tensor.obj (pairAt L i) (pairAt L j) ≫
        S.tensor.obj.map (f ×ₘ g.mop) ≫ H₀ S.tensor.obj) ≤ 1 := by
  rw [pure_tensor,unit,norm_second,one_norm,size]
  let a := layout S L (node (leaf i) (leaf j))
  let b := layout S L (leaf (u,u))
  have e : a.map b (f ≫ v.inv) (g ≫ v.inv) = (μ S.tensor.obj (pairAt L i) (pairAt L j) ≫
      S.tensor.obj.map (f ×ₘ g.mop) ≫ H₀ S.tensor.obj) ≫ (unitIso S v).inv := by
    simp only [a,b,Box.map,layout,Box.tensor,unitIso,Iso.trans_inv,Iso.symm_inv,
      μIso_hom,εIso_hom,tensorIso_inv,Iso.refl_inv,Iso.refl_hom,
      Category.comp_id,Category.assoc,η_ε_assoc,Functor.mapIso_inv,
      ← S.tensor.obj.map_comp]
    erw [id_tensorHom_id,Category.id_comp]
    rfl
  rw [← e]
  exact (a.map_le b l w _ _).trans (mul_le_one' hf hg)

end CatLib.Frobenius.CentralLift
