/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:46:08 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Pi
public import CatLib.CategoryTheory.Dagger.FunctorNorm

/-! # Detecting norms by a finite family of dagger functors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped CategoryTheory.PiAbelian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} {N : I → Type*} [Category* C] [∀ i, Category (N i)]

theorem Unitary.PreservesDagger.pi' [DaggerCategory C] [∀ i, DaggerCategory (N i)]
    {F : ∀ i, C ⥤ N i} (h : ∀ i, Unitary.PreservesDagger (F i)) :
    Unitary.PreservesDagger (Functor.pi' F) :=
  fun f => funext fun i => h i f

namespace CStarCategory

variable [Preadditive C] [Linear ℂ C] [CStarCategory C]
    [∀ i, Preadditive (N i)] [∀ i, Linear ℂ (N i)] [∀ i, CStarCategory (N i)]
    [Finite I] (F : ∀ i, C ⥤ N i) [∀ i, (F i).Additive] [∀ i, (F i).Linear ℂ]
    (h : ∀ i, Unitary.PreservesDagger (F i))

include h in
/-- A jointly faithful family of linear dagger functors detects the
norm. Individual members need not be faithful or full. -/
theorem norm_le_iff_forall [Functor.Faithful (Functor.pi' F)]
    {X Y : C} (f : X ⟶ Y) {r : ℝ} (hr : 0 ≤ r) :
    norm f ≤ r ↔ ∀ i, norm ((F i).map f) ≤ r := by
  let := CStarCategory.pi (M := N)
  rw [← norm_map_eq (Functor.pi' F) (Unitary.PreservesDagger.pi' h)]
  exact pi_norm_le_iff _ hr

include h in
theorem faithful_pi_iff_detects_norm :
    (Functor.pi' F).Faithful ↔ ∀ {X Y : C} (f : X ⟶ Y) {r : ℝ}, 0 ≤ r →
      (∀ i, norm ((F i).map f) ≤ r) → norm f ≤ r := by
  constructor
  · intro e X Y f r hr
    exact (norm_le_iff_forall F h f hr).mpr
  · intro detect
    let := CStarCategory.pi (M := N)
    apply (faithful_iff_norm_map (Functor.pi' F) (Unitary.PreservesDagger.pi' h)).mpr
    intro X Y f
    refine le_antisymm (norm_map_le _ (Unitary.PreservesDagger.pi' h) _) ?_
    exact detect f (norm_nonneg _) (norm_eval_le ((Functor.pi' F).map f))

end CStarCategory
end CatLib
