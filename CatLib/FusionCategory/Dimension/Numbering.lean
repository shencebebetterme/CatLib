/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:25:50 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # Numbering all simples by a list of Frobenius–Perron dimensions -/

@[expose] public section
namespace CatLib.FusionCategory
open CategoryTheory Finset
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  {I : Type*} [Fintype I]

/-- A list of distinct simple classes is exhaustive if its squared dimensions
account for the global dimension. -/
theorem surjective_of_sq_sum (f : I → SimpleClass C) (inj : Function.Injective f)
    (total : ∑ i, fusionFPDim k (f i).rep ^ 2 = fusionGlobalFPDim (C := C) k) :
    Function.Surjective f := by
  classical
  let := SimpleClass.fintype k C
  intro X
  by_contra miss
  have hx : X ∉ univ.image f := by simpa using miss
  let d (i : SimpleClass C) := fusionFPDim k i.rep ^ 2
  have le := sum_le_sum_of_subset_of_nonneg (f := d)
    (subset_univ (insert X (univ.image f))) (fun _ _ _ => sq_nonneg _)
  rw [sum_insert hx,sum_image inj.injOn] at le
  unfold d at le
  rw [total,← fusionGlobalFPDim_eq_sum] at le
  exact (not_lt.mpr le) (lt_add_of_pos_left _ (pow_pos (fusionFPDim_rep_pos k X) _))

/-- A simple attaining each prescribed dimension suffices if the dimensions
are pairwise distinct and have the correct sum of squares. -/
theorem exists_numbering_of_dimensions (d : I → ℝ) (inj : Function.Injective d)
    (realized : ∀ i, ∃ X : SimpleClass C, fusionFPDim k X.rep = d i)
    (total : ∑ i, d i ^ 2 = fusionGlobalFPDim (C := C) k) :
    ∃ e : I ≃ SimpleClass C, ∀ i, fusionFPDim k (e i).rep = d i := by
  choose f hf using realized
  have hi : Function.Injective f := fun i j eq =>
    inj ((hf i).symm.trans (by rw [eq,hf]))
  have sur := surjective_of_sq_sum k f hi (by simp_rw [hf]; exact total)
  exact ⟨Equiv.ofBijective f ⟨hi,sur⟩,hf⟩

end CatLib.FusionCategory
