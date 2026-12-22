/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:36:37 +08:00
-/
module

public import CatLib.Models.WZW.Fields.FusionSupport

/-! # Branching certificates from admissible translations -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

open SlTwo (realField)
variable {t : DynkinType} {k : ℕ}

/-- Any dominant translation of nonpositive level remains in the alcove. -/
theorem Weight.move (a : Weight t k)
    (d : Fin t.rank → ℤ) (p : ∀ i, 0 ≤ a.degree i + d i) (l : t.signedLevel d ≤ 0) :
    ∃ b : Weight t k, b.degree = a.degree + d := by
  let b i := (a.degree i + d i).toNat
  have e : (fun i => (b i : ℤ)) = a.degree + d := funext fun i => Int.toNat_of_nonneg (p i)
  have le : (t.level b : ℤ) ≤ t.level a.val := by
    rw [← signedLevel_cast,e,map_add,← signedLevel_cast]
    exact add_le_of_nonpos_right l
  exact ⟨⟨b,(Int.ofNat_le.mp le).trans a.property⟩,e⟩


theorem Weight.branch (a v : Weight t k) (x y : Fin t.rank → ℤ)
    (p : x ≠ y) (u : ∀ i, 0 ≤ a.degree i + x i) (r : t.signedLevel x ≤ 0)
    (w : ∀ i, 0 ≤ a.degree i + y i) (s : t.signedLevel y ≤ 0)
    (e : ∀ b : Weight t k, b.degree = a.degree + x ∨ b.degree = a.degree + y →
      mult v a b ≠ 0) :
    ∃ z, z ≠ Weight.vacuum t k ∧ mult z v v ≠ 0 ∧ mult z a a ≠ 0 := by
  obtain ⟨b,hb⟩ := a.move x u r
  obtain ⟨c,hc⟩ := a.move y w s
  have ne : b ≠ c := fun m => p (add_left_cancel
    (hb.symm.trans ((congrArg Weight.degree m).trans hc)))
  exact common_diagonal ne (e b (Or.inl hb)) (e c (Or.inr hc))

end CatLib.WZW
