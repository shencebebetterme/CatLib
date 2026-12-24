/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:36:47 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.MultifusionBlock
public import CatLib.TensorCategory.Semisimple.GrothendieckRing

/-! # The diagonal block inside a multifusion Grothendieck ring

For a simple summand of the unit, the two-sided support condition on simples
detects exactly the diagonal labels. The inclusion preserves their duals even
though it need not preserve the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory Limits GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [MultifusionCategory k C] {U : C} [Simple U] (u : Retract U (𝟙_ C))

omit [IsAlgClosed k] [Simple U] in
theorem diagonalLabel_of (i : SimpleClass (Block u u)) :
    of (diagonalLabels k u i).rep = of i.rep.obj :=
  of_iso (@SimpleClass.repOfIso C _ _ i.rep.obj (simple_diagonal_obj k u i.rep))

omit [IsAlgClosed k] in
private theorem zero_of_proper_subobject {X Y : C} [Simple Y] (f : X ⟶ Y) [Mono f]
    (h : ¬ IsIso f) : of X = 0 := by
  have z := IsZero.of_mono_eq_zero f (by by_contra ne; exact h (isIso_of_mono_of_nonzero ne))
  apply (coordinates k).injective
  rw [coordinates_of, objectGrothendieckClass_zero k z, map_zero]

omit [IsAlgClosed k] [Simple U] in
theorem diagonal_right_support (X : Block u u) : of X.obj * of U = of X.obj := by
  rw [← of_tensor]
  exact of_iso (columnIso u ⟨X.obj, X.property.2⟩)

omit [IsAlgClosed k] [Simple U] in
include u in
theorem unit_summand_idempotent : of U * of U = of U :=
  diagonal_right_support k u (blockUnit k u)

attribute [local instance] blockFusion

/-- Every ambient simple with the two support conditions occurs in the block. -/
theorem mem_diagonalLabels {i : SimpleClass C} (hi : block u u i.rep) :
    i ∈ Set.range (diagonalLabels k u) := by
  let : FusionCategory k (block u u).FullSubcategory := blockFusion k u
  let X : Block u u := ⟨i.rep, hi⟩
  let F := (block u u).ι
  have : F.PreservesMonomorphisms := by
    constructor
    intro A B f _
    have : Projective A := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
    have : Injective A := injective_of_projective _
    have : IsSplitMono f := ⟨⟨Injective.factorThru (𝟙 A) f, Injective.comp_factorThru ..⟩⟩
    infer_instance
  let : Simple (F.obj X) := inferInstanceAs (Simple i.rep)
  let := F.simple_of_simple_obj X
  refine ⟨SimpleClass.of X, ?_⟩
  rw [← SimpleClass.of_rep i]
  let := simple_diagonal_obj k u (SimpleClass.of X).rep
  exact SimpleClass.of_eq_iff.mpr ⟨F.mapIso (SimpleClass.repOfIso X)⟩

/-- A simple outside the diagonal is annihilated by the unit summand
on at least one side. -/
theorem diagonal_off {i : SimpleClass C} (h : i ∉ Set.range (diagonalLabels k u)) :
    of U * of i.rep = 0 ∨ of i.rep * of U = 0 := by
  by_cases left : IsIso (u.i ▷ i.rep)
  · right
    have : Simple (i.rep ⊗ 𝟙_ C) := Simple.of_iso (ρ_ i.rep)
    have : Mono (i.rep ◁ u.i) :=
      inferInstanceAs (Mono (u.map ((tensoringLeft C).obj i.rep)).i)
    rw [← of_tensor]
    exact zero_of_proper_subobject k (i.rep ◁ u.i) fun right =>
      h (mem_diagonalLabels k u ⟨left, right⟩)
  · left
    have : Simple (𝟙_ C ⊗ i.rep) := Simple.of_iso (λ_ i.rep)
    have : Mono (u.i ▷ i.rep) :=
      inferInstanceAs (Mono (u.map ((tensoringRight C).obj i.rep)).i)
    rw [← of_tensor]
    exact zero_of_proper_subobject k (u.i ▷ i.rep) left

private theorem dual_iff (i j : SimpleClass C) :
    i = fusionDualClass k j ↔ Nontrivial (i.rep ⊗ j.rep ⟶ 𝟙_ C) := by
  rw [← Module.finrank_pos_iff (R := k)]
  have h := tau_mul_simple k (IsMultifusionCategory.semisimple k) i j
  rw [← of_tensor, tau_of k (IsMultifusionCategory.semisimple k)] at h
  change i = dualClass k (IsMultifusionCategory.semisimple k) j ↔ _
  split at h <;> simp_all

/-- Duality of diagonal labels is ambient duality. A nonzero evaluation to
the smaller unit stays nonzero after composing with its inclusion. -/
theorem diagonalLabels_dual (i : SimpleClass (Block u u)) :
    diagonalLabels k u (fusionDualClass k i) = fusionDualClass k (diagonalLabels k u i) := by
  let j := fusionDualClass k i
  have := (dual_iff k j i).mp rfl
  obtain ⟨f, nf⟩ := exists_ne (0 : j.rep ⊗ i.rep ⟶ 𝟙_ (Block u u))
  let F := (block u u).ι
  let g : j.rep.obj ⊗ i.rep.obj ⟶ U := F.map f
  have ng : g ≠ 0 := fun h => nf (F.map_eq_zero_iff.mp h)
  let e (l : SimpleClass (Block u u)) : (diagonalLabels k u l).rep ≅ l.rep.obj :=
    @SimpleClass.repOfIso C _ _ l.rep.obj (simple_diagonal_obj k u l.rep)
  apply (dual_iff k _ _).mpr
  refine ⟨(e j ⊗ᵢ e i).hom ≫ g ≫ u.i, 0, ?_⟩
  intro z
  apply ng
  apply (cancel_mono u.i).mp
  apply (cancel_epi (e j ⊗ᵢ e i).hom).mp
  simpa using z

end CatLib.BlockMorita
