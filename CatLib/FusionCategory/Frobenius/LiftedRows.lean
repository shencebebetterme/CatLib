/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:03:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralPair
public import CatLib.FusionCategory.Frobenius.DualFrames

/-! # Simultaneously clearing the actual maps in the product source -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralLift
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] [IsAlgClosed k] {C D E R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} R]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E] [FusionCategory k R]
    (S : DeligneTensorProduct.{0,1} k D Dᴹᵒᵖ R)
    (T : DeligneTensorProduct.{0,1} k C Cᴹᵒᵖ E)
    (e : D ≌ Center C) [e.functor.Linear k]
    {I H : Type} {L : I → D} (P : FusionTree.Presentations k (FusionTree.Exterior.line S L))
open FusionTree FusionTree.Exterior
local notation "J" => T.tensor.obj


variable [S.tensor.obj.Monoidal] [Fintype (SimpleClass R)] [∀ i, Simple (L i)]
    (hc : Function.Surjective (fun i => SimpleClass.of (L i)))
    {p : PivotalStructure D} {δ : k} {ar : H → Arrow L} {w : AbsoluteValue k ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice k L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)

variable [e.inverse.Monoidal] (x : ∀ A, SumFrame L (e.inverse.obj A))
    (t : ∀ i, Partner L i) (hm : SumFrame.Mates t l w)
local notation "Q" => presentations S L hc
local notation "Y" => (fun A => SumFrame.dualImage e.inverse t A (x A))

include hm in
theorem lift_unit_pair {A B : Center C} (b : B ⟶ A) (u : A ⟶ B)
    (hb : SumFrame.pull e.inverse x l w b ≤ 1) (hu : SumFrame.pull e.inverse x l w u ≤ 1) :
    ∃ g : src S e Q x Y A ⟶ src S e Q x Y B,
      (sourceNorm S hc hp hw hz hd h).r g ≤ 1 ∧
      (forget S T e Q).map g =
        (iso S T e Q x Y A).hom ≫ (J).map (b.fᘁ ×ₘ u.f.mop) ≫ (iso S T e Q x Y B).inv :=
  pair_lift S T e hc hp hw hz hd h x Y b u
    (SumFrame.dualImage_le e.inverse t hm (x B) (x A) b hb) hu

variable [CharZero k] [e.inverse.Additive] [e.inverse.Linear k]
    (q : PivotalStructure C)
    (he : ∀ (X : Center C) [Simple X], pivotalDimension k p (e.inverse.obj X) =
      pivotalDimension k (centerPivotal q) X)

include he hm in
theorem rows :
    ∃ a : ∀ A : Center C, BlockFrame SimpleClass.rep A, ∀ A j,
      ∃ g : src S e Q x Y A ⟶ src S e Q x Y ((a A).label j).rep,
        (sourceNorm S hc hp hw hz hd h).r g ≤ 1 ∧
        (forget S T e Q).map g = (iso S T e Q x Y A).hom ≫
          (δ • (J).map (rightAdjointMate ((a A).ι j).f ×ₘ ((a A).π j).f.mop)) ≫
          (iso S T e Q x Y ((a A).label j).rep).inv := by
  let := SimpleClass.fintype k (Center C)
  obtain ⟨a,hi,hr⟩ := SumFrame.frames_of_dimensions (p := p) (q := centerPivotal q)
    e.inverse x h hw he
  refine ⟨a,fun A j => ?_⟩
  have hπ : SumFrame.pull e.inverse x l w (δ • (a A).π j) ≤ 1 := by
    rw [SumFrame.pull_scalar]
    exact (mul_le_mul_right (hr A j) _).trans (mul_inv_cancel₀ (w.pos hz).ne').le
  rw [← DiagonalObject.map_smul_right]
  exact lift_unit_pair S T e hc hp hw hz hd h x t hm ((a A).ι j) (δ • (a A).π j) (hi A j) hπ

end CatLib.Frobenius.CentralLift
