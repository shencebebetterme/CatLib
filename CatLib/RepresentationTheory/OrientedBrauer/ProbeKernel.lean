/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:13:26 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.ProbeDetection

/-! # A kernel obstruction in the completed Brauer categories

Let g be a functional on an arbitrary object D. If its kernel exists,
the rank of postcomposition by g on maps from the nth probe is the
difference of two representable dimensions. After dividing by the
number of matchings the result lies in the unit interval. By the
trace calculation this rational sequence has vanishing sufficiently
high differences, so it is constant. In particular, any functional
that vanishes on maps from the unit must vanish identically.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {t : k} {σ : Option k} {D : Completed t σ}
local notation "I" => inclusion (Word t σ)

/-- Rank of postcomposition with a functional, tested at a balanced word. -/
def testRank (g : D ⟶ (I).obj (𝟙_ _)) (n : ℕ) :=
  Module.finrank k (LinearMap.range (Linear.rightComp k (test t σ n) g))

theorem testRank_le (s : Standard σ) (g : D ⟶ (I).obj (𝟙_ _)) (n : ℕ) :
    testRank g n ≤ matchingCount (dualColor σ) n :=
  (Submodule.finrank_le _).trans_eq (finrank_test t s n)

theorem testRank_zero (g : D ⟶ (I).obj (𝟙_ _)) (n : ℕ) :
    testRank g n = 0 ↔ ∀ f : test t σ n ⟶ D, f ≫ g = 0 := by
  rw [testRank,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
  exact LinearMap.ext_iff

theorem testRank_kernel (g : D ⟶ (I).obj (𝟙_ _)) [HasKernel g] (n : ℕ) :
    testRank g n + Module.finrank k (test t σ n ⟶ kernel g) =
      Module.finrank k (test t σ n ⟶ D) := by
  let j := Linear.rightComp k (test t σ n) (kernel.ι g)
  let f := Linear.rightComp k (test t σ n) g
  have inj : Function.Injective j := fun _ _ e => (cancel_mono (kernel.ι g)).mp e
  have eq : LinearMap.ker f = LinearMap.range j := by
    ext a
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    constructor
    · intro e
      exact ⟨kernel.lift g a e, kernel.lift_ι g a e⟩
    · rintro ⟨b,rfl⟩
      change (b ≫ kernel.ι g) ≫ g = 0
      rw [Category.assoc, kernel.condition, comp_zero]
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [eq, LinearMap.finrank_range_of_inj inj] at h
  exact h

variable [CharZero k]

theorem normalized_rank (s : Standard σ) (g : D ⟶ (I).obj (𝟙_ _)) [HasKernel g] :
    PolynomialSequence (fun n => (testRank g n : ℚ) / (matchingCount (dualColor σ) n : ℚ)) := by
  apply PolynomialSequence.of_cast _
    ((polynomial_dimension s D).sub (polynomial_dimension s (kernel g)))
  intro n
  simp only [Pi.sub_apply, Rat.cast_div, Rat.cast_natCast, ← sub_div, ← testRank_kernel g n,
    Nat.cast_add, add_sub_cancel_right]

/-- A functional which kills all maps from the unit cannot have a kernel
unless it is itself zero. -/
theorem functional_eq_zero (s : Standard σ) (g : D ⟶ (I).obj (𝟙_ _)) [HasKernel g]
    (h : ∀ a : (I).obj (𝟙_ _) ⟶ D, a ≫ g = 0) : g = 0 := by
  have e : testRank g 0 = 0 := by rw [testRank_zero,test_zero]; exact h
  have b (n : ℕ) : (-1 : ℚ) ≤ (testRank g n : ℚ) / (matchingCount (dualColor σ) n : ℚ) ∧
      (testRank g n : ℚ) / (matchingCount (dualColor σ) n : ℚ) ≤ 1 := by
    have pos : (0 : ℚ) < matchingCount (dualColor σ) n := by
      exact_mod_cast matchingCount_pos (dualColor σ) n
    exact ⟨(neg_nonpos.mpr zero_le_one).trans (div_nonneg (Nat.cast_nonneg _) pos.le),
      (div_le_one pos).mpr (by exact_mod_cast testRank_le s g n)⟩
  apply probe_detects
  intro n
  apply (testRank_zero g n).mp
  have z := (normalized_rank s g).eq_initial 1 b n
  have nz : (matchingCount (dualColor σ) n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (matchingCount_pos _ _).ne'
  rw [e, Nat.cast_zero, zero_div] at z
  exact Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp z).resolve_right nz)

end CatLib.OrientedBrauer
