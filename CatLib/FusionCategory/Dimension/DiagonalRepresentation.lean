/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:38:37 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.DiagonalSupport
public import CatLib.LinearAlgebra.CornerRepresentation

/-! # Restricting an irreducible representation to a diagonal fusion category

A representation of the multifusion Grothendieck ring acts on the range of
each simple unit projector through the corresponding fusion block. At least
one such range is nonzero. Irreducibility is preserved on every such range.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory Limits GrothendieckRing CornerRepresentation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts blockFusion
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [MultifusionCategory k C] {U : C} [Simple U] (u : Retract U (𝟙_ C))
    {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (ρ : GrothendieckRing C →+* Module.End L V)

/-- The unit acts by the identity, so some simple summand acts nontrivially. -/
theorem exists_nonzero_unit_summand [Fintype (SimpleClass C)] [Nontrivial V] :
    ∃ (X : C) (_ : Simple X) (_ : Retract X (𝟙_ C)), ρ (of X) ≠ 0 := by
  classical
  by_contra! h
  apply one_ne_zero (α := Module.End L V)
  rw [← map_one ρ, ← (compositionBasis k).sum_repr (1 : GrothendieckRing C), map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_zsmul, compositionBasis_apply]
  have coeff : (compositionBasis (C := C) k).repr 1 i =
      (Module.finrank k (i.rep ⟶ 𝟙_ C) : ℤ) := by
    rw [← of_unit]
    exact coordinates_hom k (IsMultifusionCategory.semisimple k) _ _
  rw [coeff]
  by_cases d : Module.finrank k (i.rep ⟶ 𝟙_ C) = 0
  · rw [d, Nat.cast_zero, zero_smul]
  have := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero d)
  obtain ⟨f,hf⟩ := exists_ne (0 : i.rep ⟶ 𝟙_ C)
  have := mono_of_nonzero_from_simple hf
  have : Projective i.rep := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  have : Injective i.rep := injective_of_projective _
  let r : Retract i.rep (𝟙_ C) := ⟨f, Injective.factorThru (𝟙 i.rep) f, Injective.comp_factorThru ..⟩
  rw [h i.rep inferInstance r, smul_zero]

omit [IsAlgClosed k] [Simple U] in
include u in
theorem projector_idempotent : ρ (of U) * ρ (of U) = ρ (of U) := by
  rw [← map_mul, unit_summand_idempotent k u]

omit [IsAlgClosed k] [Simple U] in
theorem projector_right_support (X : Block u u) :
    ρ (of X.obj) * ρ (of U) = ρ (of X.obj) := by
  rw [← map_mul, diagonal_right_support k u X]

private theorem diagonal_add (S : ShortComplex (Block u u)) (h : S.ShortExact) :
    of S.X₂.obj = of S.X₁.obj + of S.X₃.obj := by
  let : FusionCategory k (Block u u) := blockFusion k u
  let : Projective S.X₃ := projective_of_semisimple
    (IsMultifusionCategory.semisimple k (C := Block u u)) _
  exact of_shortExact _ (h.splittingOfProjective.map (block u u).ι).shortExact

/-- The block's own Grothendieck ring acts unitally on the projector range. -/
def diagonalRepresentation :
    GrothendieckRing (Block u u) →+* Module.End L (LinearMap.range (ρ (of U))) :=
  lift (fun X : Block u u => compress (ρ (of U)) (ρ (of X.obj)))
    (by
      intro X Y e
      rw [show of X.obj = of Y.obj from of_iso ((block u u).ι.mapIso e)])
    (by
      intro S h
      rw [diagonal_add k u S h, map_add, map_add])
    (by
      intro X Y
      change compress _ (ρ (of (X.obj ⊗ Y.obj))) = _
      rw [of_tensor, map_mul, compress_mul _ (projector_right_support k u ρ X)])
    (compress_self _ (projector_idempotent k u ρ))

@[simp] theorem diagonalRepresentation_of (X : Block u u) :
    diagonalRepresentation k u ρ (of X) = compress (ρ (of U)) (ρ (of X.obj)) :=
  by rw [diagonalRepresentation, lift_of]

theorem diagonalRepresentation_simple (i : SimpleClass (Block u u)) :
    diagonalRepresentation k u ρ (of i.rep) =
      compress (ρ (of U)) (ρ (of (diagonalLabels k u i).rep)) := by
  rw [diagonalLabel_of, diagonalRepresentation_of]

theorem compress_off_diagonal (i : SimpleClass C) (hi : i ∉ Set.range (diagonalLabels k u)) :
    compress (ρ (of U)) (ρ (of i.rep)) = 0 := by
  rcases diagonal_off k u hi with h|h
  · apply compress_zero_of_left
    rw [← map_mul, h, map_zero]
  · apply compress_zero_of_right
    rw [← map_mul, h, map_zero]

/-- Invariance under the diagonal simple classes suffices for the
irreducibility test on the compressed action. -/
theorem diagonalRepresentation_irreducible [Fintype (SimpleClass C)]
    (irr : ∀ W : Submodule L V, (∀ i : SimpleClass C, ∀ v ∈ W, ρ (of i.rep) v ∈ W) →
      W = ⊥ ∨ W = ⊤)
    (W : Submodule L (LinearMap.range (ρ (of U))))
    (stable : ∀ i : SimpleClass (Block u u), ∀ v ∈ W, diagonalRepresentation k u ρ (of i.rep) v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  refine irreducible _ (compositionBasis k) ρ (projector_idempotent k u ρ) ?_ W ?_
  · simpa only [compositionBasis_apply] using irr
  intro i v hv
  rw [compositionBasis_apply]
  by_cases h : i ∈ Set.range (diagonalLabels k u)
  · obtain ⟨j,rfl⟩ := h
    rw [← diagonalRepresentation_simple]
    exact stable j v hv
  rw [compress_off_diagonal k u ρ i h, LinearMap.zero_apply]
  exact W.zero_mem

end CatLib.BlockMorita
