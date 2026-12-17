/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:35:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SeparateRows
public import CatLib.FusionCategory.Frobenius.MarkPresentation
public import CatLib.FusionCategory.Frobenius.LiftedRows
public import CatLib.FusionCategory.Frobenius.FlattenSums

/-! # Independent lifts for the powers and the simple summands -/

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

def norm : SourceNorm (P.pivot (delignePivotal ℂ S p)) w :=
  P.sourceNorm hw (pow_ne_zero 2 hz)
    (by rw [map_pow,sq]; exact mul_le_one' hd hd) (Exterior.word_lattice S hp hw h)

theorem hasSums : (norm S P hp hw hz hd h).HasSums :=
  P.hasSums hw (pow_ne_zero 2 hz)
    (by rw [map_pow,sq]; exact mul_le_one' hd hd) (Exterior.word_lattice S hp hw h)

variable {A B Z U : Center C}
    (x : SumFrame L (e.inverse.obj A)) (y : SumFrame L (e.inverse.obj B))
    (z : SumFrame L (e.inverse.obj Z)) (u : SumFrame L (e.inverse.obj U))

def mark :
    SourceMark (forget S T e P) (T.tensor.obj.obj (A.1,mop B.1)) :=
  ⟨ExteriorFunctor.pair S x y P,image S T e P x y⟩

theorem good_pair (f : A ⟶ B) (g : Z ⟶ U)
    (hf : SumFrame.norm x y l w (e.inverse.map f) ≤ 1)
    (hg : SumFrame.norm z u l w (e.inverse.map g) ≤ 1) :
    SourceMark.Good (norm S P hp hw hz hd h) (mark S T e P x z) (mark S T e P y u)
      (T.tensor.obj.map (f.f ×ₘ g.f.mop)) :=
  ⟨lift S e P x y z u f g,
    (sums_le S x y z u l w (e.inverse.map f) (e.inverse.map g)).trans (mul_le_one' hf hg),
    natural S T e P x y z u f g⟩

variable [e.inverse.Monoidal] (t : ∀ i, Partner L i) (hm : SumFrame.Mates t l w)

def pairMark : SourceMark (forget S T e P) (DiagonalObject.pair ℂ T A.1) :=
  mark S T e P (SumFrame.dualImage e.inverse t A x) x

include hm in
theorem mate_pair (b : B ⟶ A) (f : A ⟶ B)
    (hb : SumFrame.norm y x l w (e.inverse.map b) ≤ 1)
    (hf : SumFrame.norm x y l w (e.inverse.map f) ≤ 1) :
    SourceMark.Good (norm S P hp hw hz hd h) (pairMark S T e P x t) (pairMark S T e P y t)
      (T.tensor.obj.map (b.fᘁ ×ₘ f.f.mop)) := by
  have r := good_pair S T e P hp hw hz hd h _ _ x y (rightAdjointMate b) f
    (SumFrame.dualImage_le e.inverse t hm y x b hb) hf
  rw [centerRightMate_underlying] at r
  exact r

variable [e.inverse.Additive] [e.inverse.Linear ℂ]
    (j : ∀ i : SimpleClass (Center C), SumFrame L (e.inverse.obj i.rep))

include hm in
theorem marked_rows :
    ∃ r : BlockFrame SimpleClass.rep A, ∀ i,
      SourceMark.Good (norm S P hp hw hz hd h) (pairMark S T e P x t)
        (pairMark S T e P (j (r.label i)) t)
        (δ • T.tensor.obj.map (rightAdjointMate (r.ι i).f ×ₘ (r.π i).f.mop)) := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨r,hi,hr⟩ := SumFrame.frame_at e.inverse x h hw j
  refine ⟨r,fun i => ?_⟩
  rw [← DiagonalObject.map_smul_right]
  refine mate_pair S T e P hp hw hz hd h x _ t hm (r.ι i) (δ • r.π i) (hi i) ?_
  rw [Functor.map_smul,SumFrame.scalar]
  exact (mul_le_mul_right (hr i) _).trans (mul_inv_cancel₀ (w.pos hz).ne').le

end CatLib.Frobenius.CentralLift
