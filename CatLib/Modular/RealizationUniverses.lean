/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:38:10 +08:00
-/
module

public import CatLib.Modular.MarkingTransport
public import CatLib.Modular.JointRealization
public import CatLib.FusionCategory.BraidedHomResize

/-! # Universe independence of realizability

An object universe can be prescribed freely. The exact restriction on
the Hom universe is that it contains a copy of the ground field, as
witnessed by the endomorphisms of the tensor unit. This applies both to
an integral modular datum and to a pair of raw matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k] {I : Type*}
    {C : Type*} [Category* C] [BraidedFusionCategory k C]

section Integral
variable [Fintype I] [DecidableEq I] {D : ModularDatum k I}

/-- A labelled realization can be presented in any admissible universes. -/
theorem Categorification.exists_in_universes [Small.{v} k] (Q : D.Categorification C) :
    ∃ (B : Type u) (_ : Category.{v} B) (_ : BraidedFusionCategory k B),
      Nonempty (D.Categorification B) := by
  obtain ⟨B, c, b, ⟨E⟩⟩ := BraidedFusionCategory.exists_model_of_small_field.{u,v} k C
  exact ⟨B, c, b, ⟨Q.transport E.symm.equiv⟩⟩

/-- A realization in an arbitrary category suffices for realizability. -/
theorem Categorification.isRealizable (Q : D.Categorification C) : D.IsRealizable :=
  Categorification.exists_in_universes.{w+1,w} Q

theorem IsRealizable.exists_in_universes [Small.{v} k] (h : D.IsRealizable) :
    ∃ (B : Type u) (_ : Category.{v} B) (_ : BraidedFusionCategory k B),
      Nonempty (D.Categorification B) := by
  obtain ⟨B, c, b, ⟨Q⟩⟩ := h
  exact Q.exists_in_universes

/-- Necessary and sufficient size condition for a realization of an integral datum. -/
theorem exists_in_universes_iff (D : ModularDatum k I) :
    (∃ (B : Type u) (_ : Category.{v} B) (_ : BraidedFusionCategory k B),
      Nonempty (D.Categorification B)) ↔ Small.{v} k ∧ D.IsRealizable := by
  constructor
  · rintro ⟨B, c, b, ⟨Q⟩⟩
    exact ⟨TensorCategory.small_field k B, Q.isRealizable⟩
  · rintro ⟨small, h⟩
    exact h.exists_in_universes

theorem realizable_iff_exists_in_universes [Small.{v} k] (D : ModularDatum k I) :
    D.IsRealizable ↔ ∃ (B : Type u) (_ : Category.{v} B) (_ : BraidedFusionCategory k B),
      Nonempty (D.Categorification B) := by
  rw [exists_in_universes_iff, and_iff_right (inferInstance : Small.{v} k)]

end Integral

namespace JointRealizable
variable {a : I} {S : Matrix I I k} {T : I → k}

private theorem resize [Small.{v} k] (r : RibbonStructure C) (e : I ≃ SimpleClass C)
    (m : r.IsModular k) (h : e a = fusionUnitClass k)
    (hs : ∀ i j, r.sMatrix k (e i) (e j) = S i j)
    (ht : ∀ i, twistScalar k r (e i) = (T i)⁻¹) :
    ∃ (B : Type u) (_ : Category.{v} B) (_ : BraidedFusionCategory k B)
      (s : RibbonStructure B) (f : I ≃ SimpleClass B),
      s.IsModular k ∧ f a = fusionUnitClass k ∧
      (∀ i j, s.sMatrix k (f i) (f j) = S i j) ∧
      ∀ i, twistScalar k s (f i) = (T i)⁻¹ := by
  obtain ⟨B, c, b, ⟨E⟩⟩ := BraidedFusionCategory.exists_model_of_small_field.{u,v} k C
  let F := ModularDataEquiv.transport E.symm r
  exact ⟨B, c, b, _, e.trans F.labels, F.modular_iff.mp m,
    F.transport_entries (p := e) (τ := fun i => (T i)⁻¹) h hs ht⟩

/-- Joint realization of raw matrices needs no restriction on the
universes of the chosen realization. -/
theorem of_entries (r : RibbonStructure C) (e : I ≃ SimpleClass C)
    (m : r.IsModular k) (h : e a = fusionUnitClass k)
    (hs : ∀ i j, r.sMatrix k (e i) (e j) = S i j)
    (ht : ∀ i, twistScalar k r (e i) = (T i)⁻¹) :
    JointRealizable a S T :=
  resize.{w+1,w} r e m h hs ht

theorem exists_in_universes [Small.{v} k] (h : JointRealizable a S T) :
    ∃ (B : Type u) (_ : Category.{v} B) (_ : BraidedFusionCategory k B)
      (s : RibbonStructure B) (f : I ≃ SimpleClass B),
      s.IsModular k ∧ f a = fusionUnitClass k ∧
      (∀ i j, s.sMatrix k (f i) (f j) = S i j) ∧
      ∀ i, twistScalar k s (f i) = (T i)⁻¹ := by
  obtain ⟨B, c, b, r, e, m, h, hs, ht⟩ := h
  exact resize r e m h hs ht

/-- Exact universe criterion for a realization of raw modular matrices. -/
theorem exists_in_universes_iff :
    (∃ (B : Type u) (_ : Category.{v} B) (_ : BraidedFusionCategory k B)
      (s : RibbonStructure B) (f : I ≃ SimpleClass B),
      s.IsModular k ∧ f a = fusionUnitClass k ∧
      (∀ i j, s.sMatrix k (f i) (f j) = S i j) ∧
      ∀ i, twistScalar k s (f i) = (T i)⁻¹) ↔ Small.{v} k ∧ JointRealizable a S T := by
  constructor
  · rintro ⟨B, c, b, r, e, m, h, hs, ht⟩
    exact ⟨TensorCategory.small_field k B, of_entries r e m h hs ht⟩
  · rintro ⟨small, h⟩
    exact h.exists_in_universes

end JointRealizable
end CatLib.ModularDatum
