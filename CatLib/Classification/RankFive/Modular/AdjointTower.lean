/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:56:09 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointAnchor
public import CatLib.Classification.RankFive.Modular.AdjointOperator
public import CatLib.Classification.RankFive.Modular.AdjointSkein
public import CatLib.FusionCategory.Braid.Tower.SpanTransfer

/-! # Reconstructing the tensor category of the adjoint A₂ rule

Choose a spherical pivot and a root of its dimension equation. The
unbraided tower at this root is compared to a braided realization. The
trace pairing and equality of dimensions transfer fullness to the new
tower. The marked unit projection and both embeddings of blocks recover
a tensor equivalence, and the sixth power reads off the labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
open BraidTower Strands TensorLink

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule)
    (p : PivotalStructure C) (hp : p.IsSpherical)
local notation "X" => SimpleClass.rep (e 3)
local notation "Y" => SimpleClass.rep (e 4)

variable {q : ℂ} (n : IsPrimitiveRoot q 7)
    (d : pivotalDimension ℂ p X = 1 + q + q⁻¹)

/-- The local rule supplied by the tensor category alone, at either
orientation of its dimension character. -/
def system (h : categoryTable ℂ e = rule) (p : PivotalStructure C) (hp : p.IsSpherical)
    {q : ℂ} (n : IsPrimitiveRoot q 7) (d : pivotalDimension ℂ p X = 1 + q + q⁻¹)
    (v : Retract Y (X ⊗ X)) :
    LocalRule (parameters q) X (shapeOf q (n.ne_zero (by decide))) where
  pivot := p
  operator := operator q v
  unit := ()
  dim := (pivotalScalarTrace_id ℂ p X).trans d
  nonzero := ne_of_eq_of_ne d.symm (pivotal_ne h p hp).1
  twist := (operator_trace h p hp (n.ne_zero (by decide)) d v).trans (congrArg (q * ·) d)
  square := by
    change _ = (q ^ 5) • 𝟙 _ + (q ^ 2 - q ^ 3) • _ + (1:ℂ) • (0 : X ⊗ X ⟶ X ⊗ X)
    rw [smul_zero,add_zero,operator_square]
  eigen := by simp [shapeOf,Shape.cut]
  active := one_ne_zero
  yangBaxter := operator_braid h p hp (n.ne_zero (by decide)) d v

include h

theorem covers_square : Covers ((e 1).rep ⊗ (e 1).rep) := by
  intro i
  exact occurs_iff.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr (full_square h i))

variable {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    {f : Fin 5 ≃ SimpleClass D} (k : categoryTable ℂ f = rule) (r : RibbonStructure D)
local notation "T" => twistScalar ℂ r (f 3)
local notation "U" => SimpleClass.rep (f 3)
include k hp

/-- No braiding is assumed on the source of the comparison. -/
theorem compare_tensor_small
    (m : pivotalDimension ℂ p X = ribbonSimpleDimensionOver ℂ r (f 3)) :
    ∃ F : C ≌ D, F.functor.Linear ℂ ∧ Nonempty F.functor.Monoidal ∧
      ∀ i, SimpleClass.equivOfEquivalence F (e i) = f i := by
  obtain ⟨⟨v⟩,⟨u⟩⟩ := projector_retracts h
  obtain ⟨⟨w⟩,⟨u'⟩⟩ := projector_retracts k
  let s := system h p hp (primitive k r) (m.trans (dim k r)) v
  let t := (skein k r).system
  have full : t.Spans := spans k r
  have full' : s.Spans := LocalRule.spans_of_finrank full
    (fun j => tower_hom_finrank_eq h k 3 j j)
  let z := (pivotalDimension ℂ p X + 1)⁻¹
  have nz : 1 - z ≠ 0 := by
    rw [sub_ne_zero,ne_comm]
    simp only [z,ne_eq,inv_eq_one,add_eq_right]
    exact (pivotal_ne h p hp).1
  have sc := left_right_left h p hp v u
  have tc := left_right_left k _ r.isSpherical w u'
  have eq : pivotalDimension ℂ p X =
      pivotalDimension ℂ r.toBraidingTwist.toPivotal U := m
  rw [← eq] at tc
  have a : (triple s t).Anchored u u' :=
    anchor s t (v:=v) (w:=w) (primitive k r) rfl (crossing_eq k r w) nz sc tc
  have c : (triple s t).Coherent := triple_coherent s t
  obtain ⟨F,lin,mon,⟨six⟩⟩ := Strands.monoidal full' full
    (a:=(triple s t).join (triple s t)) (Coherent.join c c)
    (u:=unitPair u) (v:=unitPair u') (Anchored.projection (Anchored.double a))
    (covers h) (covers k) (S:=(f 1).rep) (covers_square k)
  exact ⟨F,lin,mon,labels_of_sixth h k F lin mon six⟩

end CatLib.AdjointThreeFour
