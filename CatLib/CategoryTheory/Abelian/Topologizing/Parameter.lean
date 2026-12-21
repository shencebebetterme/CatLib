/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:35:19 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.Exact

/-! # Exactness in an additive parameter can be tested on homogeneous objects -/
@[expose] public section
noncomputable section
namespace CatLib.Topologizing.Decomposition
open CategoryTheory Category Limits
open scoped Classical ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {M C N ι : Type*} [Category* M] [Abelian M] [Category* C] [Abelian C]
    [Category* N] [Abelian N] {P : ι → Topologizing M} (D : Decomposition P)
    (F : M ⥤ C ⥤ N) [∀ x, (F.obj x).Additive] [F.Additive] (x : M)
set_option quotPrecheck false
local notation "T" i:max => F.obj (D.pieceObj i x).obj
include D

theorem exact_at (S : ShortComplex C) (h : ∀ i, (S.map (T i)).Exact) :
    (S.map (F.obj x)).Exact := by
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  apply D.middle (F ⋙ (evaluation C N).obj S.X₂) (X := x)
  intro i
  apply (h i).comp_eq_zero
  · erw [assoc,← (F.map (D.out i x)).naturality S.g,← assoc,kernel.condition,zero_comp]
  · erw [← assoc,(F.map (D.inc i x)).naturality S.f,assoc,cokernel.condition,comp_zero]

theorem exact_parameter (h : ∀ i, PreservesFiniteLimits (T i) ∧ PreservesFiniteColimits (T i)) :
    PreservesFiniteLimits (F.obj x) ∧ PreservesFiniteColimits (F.obj x) := by
  constructor
  · apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
    intro S t
    have a i := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mp (h i).1 S t
    refine ⟨D.exact_at F x S (fun i => (a i).1),?_⟩
    apply Preadditive.mono_of_cancel_zero
    intro Z u e
    rw [← comp_id u]
    apply D.middle (F ⋙ (evaluation C N).obj S.X₁) (X := x)
    intro i
    have v : u ≫ (F.map (D.out i x)).app S.X₁ = 0 := by
      have := (a i).2
      apply (cancel_mono ((T i).map S.f)).mp
      erw [assoc,← (F.map (D.out i x)).naturality,← assoc,e,zero_comp,zero_comp]
    erw [v,zero_comp]
  · apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr
    intro S t
    have a i := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mp (h i).2 S t
    refine ⟨D.exact_at F x S (fun i => (a i).1),?_⟩
    apply Preadditive.epi_of_cancel_zero
    intro Z u e
    rw [← id_comp u]
    apply D.middle (F ⋙ (evaluation C N).obj S.X₃) (X := x)
    intro i
    have v : (F.map (D.inc i x)).app S.X₃ ≫ u = 0 := by
      have := (a i).2
      apply (cancel_epi ((T i).map S.g)).mp
      erw [← assoc,(F.map (D.inc i x)).naturality,assoc,e,comp_zero,comp_zero]
    erw [v,comp_zero]

end CatLib.Topologizing.Decomposition
