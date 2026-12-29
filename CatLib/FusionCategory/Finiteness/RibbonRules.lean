/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:40:37 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.RibbonComparison
public import CatLib.NumberTheory.TorsionRoots
import CatLib.TensorCategory.Ribbon.Vafa.Torsion

/-! # Simultaneous transport of fusion coefficients and ribbon twists

The identification of roots of unity only uses the two embeddings of
the common field. All simple labels and every ribbon structure are
compared with that single multiplicative identification.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k l p : Type*} [Field k] [Field l] [Field p]
    [IsAlgClosed k] [IsAlgClosed l] [IsAlgClosed p]

/-- The twist scalar as an element of the group of all roots of unity. -/
def FusionCenter.twistRoot (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (r : RibbonStructure C) (i : SimpleClass C) : CommMonoid.torsion k :=
  ⟨twistScalar k r i,by
    let := SimpleClass.fintype k C
    exact twistScalar_isOfFinOrder k r i (Vafa.simpleTwist_isOfFinOrder k r i)⟩

@[simp] theorem FusionCenter.twistRoot_val (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (r : RibbonStructure C) (i : SimpleClass C) : (twistRoot k r i).val = twistScalar k r i := rfl

/-- Fusion-rule and ribbon correspondences over a fixed identification of roots. -/
structure RibbonRuleComparison (f : CommMonoid.torsion k ≃* CommMonoid.torsion l)
    (C D : Type*) [Category* C] [Category* D] [FusionCategory k C] [FusionCategory l D]
    [BraidedCategory C] [BraidedCategory D] where
  labels : SimpleClass C ≃ SimpleClass D
  fusion : PreservesFusionRules k l labels
  ribbons : RibbonStructure C ≃ RibbonStructure D
  twist : ∀ r i, f (twistRoot k r i) = twistRoot l (ribbons r) (labels i)

namespace RibbonRuleComparison
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [FusionCategory k C] [FusionCategory l D] [FusionCategory p E]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
    {f : CommMonoid.torsion k ≃* CommMonoid.torsion l}
    {g : CommMonoid.torsion l ≃* CommMonoid.torsion p}
    (a : RibbonRuleComparison f C D)

/-- Compose scalar comparisons with all choices of ribbon structure. -/
def trans (b : RibbonRuleComparison g D E) : RibbonRuleComparison (f.trans g) C E where
  labels := a.labels.trans b.labels
  fusion i j t := (a.fusion i j t).trans (b.fusion _ _ _)
  ribbons := a.ribbons.trans b.ribbons
  twist r i := (congrArg g (a.twist r i)).trans (b.twist _ _)

theorem primitive_iff (r : RibbonStructure C) (i : SimpleClass C) (m n : ℕ) :
    IsPrimitiveRoot (twistScalar l (a.ribbons r) (a.labels i) ^ m) n ↔
      IsPrimitiveRoot (twistScalar k r i ^ m) n := by
  have e := TorsionRoots.primitive_iff (n:=n) f (twistRoot k r i ^ m)
  rw [map_pow,a.twist] at e
  exact e

end RibbonRuleComparison

namespace CommonBraidedForm
variable {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory l D] (r : CommonBraidedForm k l C D)

/-- The identification on all roots, independent of the simple object and twist. -/
def roots : CommMonoid.torsion k ≃* CommMonoid.torsion l :=
  (TorsionRoots.equiv r.left.field).symm.trans (TorsionRoots.equiv r.right.field)

theorem roots_twist (a : RibbonStructure C) (i : SimpleClass C) :
    r.roots (twistRoot k a i) = twistRoot l (r.ribbonEquiv a) (r.labels i) := by
  obtain ⟨z,u,v⟩ := r.ribbonEquiv_spec a i
  let x : CommMonoid.torsion r.K := ⟨z,(TorsionRoots.mem_iff r.left.field).mp (by
    rw [u]
    exact (twistRoot k a i).property)⟩
  have h : TorsionRoots.equiv r.left.field x = twistRoot k a i := Subtype.ext u
  rw [roots,MulEquiv.trans_apply,← h,MulEquiv.symm_apply_apply]
  exact Subtype.ext v

def ribbonRules : RibbonRuleComparison r.roots C D where
  labels := r.labels
  fusion := r.multiplicity
  ribbons := r.ribbonEquiv
  twist := r.roots_twist

end CommonBraidedForm
end CatLib
