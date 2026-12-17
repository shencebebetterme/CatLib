/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:56:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralLift

/-! # The lift of a column mate paired with a row -/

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

variable (x : ∀ A, SumFrame L (e.inverse.obj A))
    (y : ∀ A, SumFrame L (e.inverse.obj (Aᘁ : Center C)))

def src (A : Center C) : P.Obj :=
  ExteriorFunctor.pair S (y A) (x A) P

def iso (A : Center C) : (forget S T e P).obj (src S e P x y A) ≅
    (J).obj ((A.1ᘁ : C),mop A.1) :=
  image S T e P (y A) (x A)


local notation "Q" => presentations S L hc

theorem pair_lift {A B : Center C} (b : B ⟶ A) (u : A ⟶ B)
    (hb : SumFrame.norm (y A) (y B) l w (e.inverse.map (rightAdjointMate b)) ≤ 1)
    (hu : SumFrame.norm (x A) (x B) l w (e.inverse.map u) ≤ 1) :
    ∃ g : src S e Q x y A ⟶ src S e Q x y B,
      (sourceNorm S hc hp hw hz hd h).r g ≤ 1 ∧
      (forget S T e Q).map g =
        (iso S T e Q x y A).hom ≫ (J).map (b.fᘁ ×ₘ u.f.mop) ≫ (iso S T e Q x y B).inv := by
  refine ⟨lift S e Q (y A) (y B) (x A) (x B) (rightAdjointMate b) u,?_,?_⟩
  · exact (ExteriorFunctor.lift_le S (y A) (y B) (x A) (x B) hc hp hw hz hd h
      (e.inverse.map (rightAdjointMate b)) (e.inverse.map u)).trans (mul_le_one' hb hu)
  · have eq := natural S T e Q (y A) (y B) (x A) (x B) (rightAdjointMate b) u
    rw [centerRightMate_underlying] at eq
    apply (cancel_mono (iso S T e Q x y B).hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact eq

end CatLib.Frobenius.CentralLift
