/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:29:40 +08:00
-/
import CatLib.BraidGroup.BurauImage
import CatLib.Models.SlTwo.DiskPairing
import CatLib.Models.SlTwo.Habiro

/-! # Infinite projective order in the reduced Burau action -/

open CatLib SlTwo ArtinBraid ArtinBraid.Burau

-- Four strands suffice in every admissible level, including level eight.
example {k n : ℕ} (hk : 3 ≤ k) (h4 : k ≠ 4) (hn : 4 ≤ n) :
    let X := projective (Units.mk0 _ (qPhase_ne_zero k 1)) n
    (Set.range (X.conjugation X)).Infinite := by
  apply infinite_image_of_parameter _ (r := k+2) (by omega) (by omega) _ (by omega) (fun _ => hn)
  change IsPrimitiveRoot (qPhase k 1 ^ 2) (k+2)
  rw [qPhase_pow]
  exact isPrimitiveRoot_qPhase_two k

-- The three-strand criterion still applies at the smallest admissible level.
example (v : ℂˣ) (hv : IsPrimitiveRoot ((v:ℂ)^2) 5) :
    (Set.range ((projective v 3).conjugation (projective v 3))).Infinite :=
  infinite_image_of_parameter v (by decide) (by decide) hv (by decide) (by decide)

#print axioms Matrix.norm_trace_pow_le_of_scalar_pow
#print axioms Matrix.scalar_pow_quotient
#print axioms CatLib.pow_ne_smul_one_of_trace_eq
#print axioms CatLib.pow_ne_smul_one_of_trace_sq_eq_ten
#print axioms CatLib.ProjectiveRep.conjugation_pow_eq_one_iff
#print axioms CatLib.ProjectiveRep.OnBlock.infinite_image
#print axioms CatLib.SlTwo.DiskTwists.infinite_image_of_quotient_twists
#print axioms CatLib.SlTwo.DiskTwists.infinite_image_of_two_pairings
#print axioms CatLib.SlTwo.DiskTwists.infinite_image_of_three_pairings
#print axioms CatLib.ArtinBraid.Burau.infinite_order_three
#print axioms CatLib.ArtinBraid.Burau.infinite_order_four
#print axioms CatLib.ArtinBraid.Burau.infinite_image_of_parameter
