/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:01:41 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Prime
public import CatLib.FusionCategory.Dimension.Join
public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer

/-! # The common orthogonal complement of a noncentralizing pair -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open Tannaka FiniteGroupRepresentations ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
variable {C : Type (u+1)} [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] {L : Type u} [Group L] [Fintype L]
attribute [local instance] nonzero

variable (j : LinearBraidedEmbedding k (FDRep k G) C) (i : LinearBraidedEmbedding k (FDRep k L) C)

variable [IsSimpleGroup G] [IsSimpleGroup L]

omit [IsSimpleGroup L] in
theorem disjoint_centralizer (h : ¬ image j ≤ (image i).centralizer) :
    Disjoint (image j) (image i).centralizer := by
  rw [disjoint_iff]
  exact ((image_atom j).le_iff.mp inf_le_left).resolve_right
    (fun eq => h (eq ▸ inf_le_right))

omit [IsSimpleGroup L] in
theorem card_le (nd : IsMugerNondegenerate C) (h : ¬ image j ≤ (image i).centralizer) :
    Nat.card G ≤ Nat.card L := by
  have le := strictMono_fpDim.monotone (show image j ⊔ (image i).centralizer ≤ ⊤ from le_top)
  have eq := (image j).fpDim_mul_eq_sup_mul_inf (image i).centralizer
  rw [(disjoint_centralizer j i h).eq_bot,bottom_eq_trivial,fpDim_trivial,mul_one] at eq
  rw [← eq,fpDim_top,← (image i).fpDim_mul_centralizer_of_ambient_nondegenerate nd] at le
  have a := le_of_mul_le_mul_right le (image i).centralizer.fpDim_pos
  rw [image_dim,image_dim] at a
  exact_mod_cast a

theorem pair_group (nd : IsMugerNondegenerate C) (h : ¬ image j ≤ (image i).centralizer) :
    Nonempty (G ≃* L) := by
  have w := mt (le_centralizer_iff ..).mpr h
  let : Fact (Nat.card G).Prime := ⟨prime_of_not_centralizing j i w⟩
  exact ⟨mulEquivOfPrimeCardEq rfl (le_antisymm (card_le i j nd w) (card_le j i nd h))⟩

omit [IsSimpleGroup L] in
theorem disjoint_complement (h : ¬ image j ≤ (image i).centralizer) :
    Disjoint (image j) (image j ⊔ image i).centralizer := by
  rw [centralizer_sup]
  exact (disjoint_centralizer j i h).mono_right inf_le_right

theorem complement_dim (nd : IsMugerNondegenerate C) (h : ¬ image j ≤ (image i).centralizer) :
    (image j ⊔ image i).centralizer.fpDim =
      fusionGlobalFPDim (C := C) k / (Nat.card G : ℝ)^2 := by
  have d := (image_atom j).disjoint_of_ne (image_atom i)
    (fun eq => h (by rw [eq]; exact (image_even i).1))
  have dim := (image j).fpDim_mul_eq_sup_mul_inf (image i)
  obtain ⟨e⟩ := pair_group j i nd h
  rw [d.eq_bot,bottom_eq_trivial,fpDim_trivial,mul_one,image_dim,image_dim,
    ← Nat.card_congr e.toEquiv,← sq] at dim
  rw [dim,← (image j ⊔ image i).fpDim_mul_centralizer_of_ambient_nondegenerate nd,
    mul_div_cancel_left₀ _ (fpDim_pos _).ne']

end CatLib.FusionSeries
