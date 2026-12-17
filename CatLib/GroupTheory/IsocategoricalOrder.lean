/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:34:58 +08:00
-/
module

public import CatLib.GroupTheory.IsocategoricalDatum
public import CatLib.RepresentationTheory.Projective.RegularCriterion
public import Mathlib.GroupTheory.PGroup

/-! # The symplectic subgroup has square order -/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]
namespace Datum
variable (D : Datum G)
local notation "W" => D.A →* ℂˣ
local notation "K" => G ⧸ D.A
variable [Finite G]

theorem card_square : IsSquare (Nat.card D.A) := by
  obtain ⟨S⟩ := D.exists_system
  let j (χ ψ : W) := S.j χ ψ
  have c : IsActionGroupoidCocycle (1 : (W) →* Equiv.Perm Unit) (fun _ => j) := by
    constructor
    · simp [j]
    · simp [j]
    · intro _ x y z
      simp only [j,map_mul,MonoidHom.mul_apply]
      simp only [mul_left_comm,mul_comm]
  have t : IsCentralType ℂ (W) := by
    refine ⟨j,c,ProjectiveRep.isSimpleRing_of_no_regular c (by exact_mod_cast (Nat.card_pos (α := W)).ne') ?_⟩
    intro χ n
    obtain ⟨ψ,ne⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity D.A ℂ
      (show D.R χ ≠ 1 from fun e => n (D.R.injective (e.trans (map_one _).symm)))
    refine ⟨ψ,show ψ * χ = χ * ψ from mul_comm _ _,fun e => ne ?_⟩
    rw [S.skew]
    exact div_eq_one.mpr e
  rw [← Nat.card_congr D.R.toEquiv]
  exact t.card_isSquare

theorem card_two (hp : IsPGroup 2 D.A) : ∃ m : ℕ, Nat.card D.A = 2^(2*m) := by
  obtain ⟨a,e⟩ := D.card_square
  obtain ⟨r,t⟩ := hp.exists_card_eq
  have d : a ∣ 2^r := by rw [← t,e]; exact dvd_mul_right _ _
  obtain ⟨m,_,h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  exact ⟨m,by rw [e,h,two_mul,pow_add]⟩

end Datum
end CatLib.Isocategorical
