/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:40:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumAssociators

/-! # Bounds for the unit constraints with a chosen presentation of the unit -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C] {X Y Z : C}
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

namespace SumFrame

def along (x : SumFrame L X) (e : X ≅ Y) : SumFrame L Y where
  size := x.size
  label := x.label
  ι i := x.ι i ≫ e.hom
  π i := e.inv ≫ x.π i
  diag i := by rw [Category.assoc,Iso.hom_inv_id_assoc,x.diag]
  off i j hne := by rw [Category.assoc,Iso.hom_inv_id_assoc,x.off i j hne]
  total := by
    simp only [Category.assoc]
    simp_rw [← Category.assoc (x.π _)]
    rw [← Preadditive.comp_sum,← Preadditive.sum_comp,x.total,Category.id_comp,Iso.inv_hom_id]

variable {u : FusionTree I} (e : u.obj L ≅ 𝟙_ C)

structure Unitors (u : FusionTree I) (e : u.obj L ≅ 𝟙_ C) {d : FusionTree I × FusionTree I → ℕ}
    (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) : Prop where
  left : ∀ i, a.sizes w (node u i) i (e.hom ▷ i.obj L ≫ (λ_ (i.obj L)).hom) ≤ 1
  leftInv : ∀ i, a.sizes w i (node u i) ((λ_ (i.obj L)).inv ≫ e.inv ▷ i.obj L) ≤ 1
  right : ∀ i, a.sizes w (node i u) i (i.obj L ◁ e.hom ≫ (ρ_ (i.obj L)).hom) ≤ 1
  rightInv : ∀ i, a.sizes w i (node i u) ((ρ_ (i.obj L)).inv ≫ i.obj L ◁ e.inv) ≤ 1

def unit : SumFrame L (𝟙_ C) := along (one (k := k) L u) e

variable {e} (x : SumFrame L X) (h : WordLattice p δ ar w a) (c : Unitors u e a w)
include h c

theorem left_hom : norm (tensor (unit e) x) x a w (λ_ X).hom ≤ 1 := by
  apply by_columns _ _ h
  intro i
  let j := (pair (unit e) x i).2
  refine ⟨j,_,c.left (x.label j),?_⟩
  change ((𝟙 _ ≫ e.hom) ⊗ₘ x.ι j) ≫ (λ_ X).hom = _
  rw [Category.id_comp,MonoidalCategory.tensorHom_def,Category.assoc,leftUnitor_naturality,Category.assoc]

theorem left_inv : norm x (tensor (unit e) x) a w (λ_ X).inv ≤ 1 := by
  apply by_columns _ _ h
  intro i
  refine ⟨(pair (unit e) x).symm (⟨0,Nat.zero_lt_one⟩,i),?_⟩
  dsimp only [tensor]
  erw [Equiv.apply_symm_apply]
  refine ⟨_,c.leftInv (x.label i),?_⟩
  change x.ι i ≫ (λ_ X).inv = _ ≫ ((𝟙 _ ≫ e.hom) ⊗ₘ x.ι i)
  rw [Category.id_comp,MonoidalCategory.tensorHom_def,Category.assoc,← Category.assoc (e.inv ▷ _),
    ← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,Category.id_comp,leftUnitor_inv_naturality]

theorem right_hom : norm (tensor x (unit e)) x a w (ρ_ X).hom ≤ 1 := by
  apply by_columns _ _ h
  intro i
  let j := (pair x (unit e) i).1
  refine ⟨j,_,c.right (x.label j),?_⟩
  change (x.ι j ⊗ₘ (𝟙 _ ≫ e.hom)) ≫ (ρ_ X).hom = _
  rw [Category.id_comp,tensorHom_def',Category.assoc,rightUnitor_naturality,Category.assoc]

theorem right_inv : norm x (tensor x (unit e)) a w (ρ_ X).inv ≤ 1 := by
  apply by_columns _ _ h
  intro i
  refine ⟨(pair x (unit e)).symm (i,⟨0,Nat.zero_lt_one⟩),?_⟩
  dsimp only [tensor]
  erw [Equiv.apply_symm_apply]
  refine ⟨_,c.rightInv (x.label i),?_⟩
  change x.ι i ≫ (ρ_ X).inv = _ ≫ (x.ι i ⊗ₘ (𝟙 _ ≫ e.hom))
  rw [Category.id_comp,tensorHom_def',Category.assoc,← Category.assoc (_ ◁ e.inv),
    ← whiskerLeft_comp,Iso.inv_hom_id,whiskerLeft_id,Category.id_comp,rightUnitor_inv_naturality]

end SumFrame
end CatLib.Frobenius.FusionTree
