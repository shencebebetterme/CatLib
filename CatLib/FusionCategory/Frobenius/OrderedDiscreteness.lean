/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:28:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FaceTraceCriterion

/-! # Joint detection and discreteness of the exceptional character sets -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000


namespace Association

open ArtinBraid Disk.Cuts Sphere Blocks External
variable {n r ℓ p i j : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

theorem ordered_unique {π : GroupOf r n →ₜ* GroupOf r n}
    (a : Act (ordered r n) f σ) (b : Act (ordered r n) f π) : σ = π := by
  apply ContinuousMonoidHom.ext
  apply on_intervals (σ.toMonoidHom.eqLocus π.toMonoidHom)
    (isClosed_eq σ.continuous π.continuous)
  intro i j ij jn
  exact mul_left_cancel ((a _ _ ij jn).trans (b _ _ ij jn).symm)

theorem ordered_discrete_iff (hr : 0 < r) (w : ∀ n, 5 ≤ n → WeightedFaces r n) :
    (∀ n, OrderedBoundaryAt n r) ↔ ∀ n, 5 ≤ n → FiniteFaceTraces n r := by
  rw [ordered_iff]
  exact forall_congr' fun n => forall_congr' fun h => (w n h).finite_iff hr h

theorem remaining_discrete_iff (hr : 3 ≤ r) (w : ∀ n, 6 ≤ n → WeightedFaces r n) :
    (∀ n, 6 ≤ n → RemainingBoundary n r) ↔ ∀ n, 6 ≤ n → FiniteFaceTraces n r := by
  rw [remaining_iff hr]
  exact forall_congr' fun n => forall_congr' fun h => (w n h).finite_iff (by omega) (by omega)

end Association

end CatLib.Frobenius.Growth
