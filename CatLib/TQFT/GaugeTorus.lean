module

public import CatLib.TQFT.FiniteGauge
public import CatLib.TQFT.TorusHolonomy
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Finite gauge theory on tori

Counting commuting tuples on `Tⁿ⁺¹` gives the dimension of the space of
states on `Tⁿ`. For `n = 2` this is the three-torus partition function
and the torus degeneracy of untwisted finite gauge theory.
-/

@[expose] public section
noncomputable section
namespace CatLib.TQFT.FiniteGauge
variable {p : ℝ} [Fact (0 < p)] {ι : Type*} [Fintype ι]

section Group
variable (G : Type*) [Group G]

/-- Winding numbers and coordinate generators give the simultaneous
holonomies of a field on the topological torus `(S¹)^ι`. -/
def basedTorusFields (z : ι → AddCircle p) :
    (FundamentalGroup (ι → AddCircle p) z →* G) ≃
      {f : ι → G // ∀ i j, Commute (f i) (f j)} :=
  (fundamentalTorus z).monoidHomCongrLeftEquiv.trans (torusHolonomy ι G)

variable [Finite G]

/-- On `T³` this is the number of commuting triples divided by `|G|`. -/
theorem invariant_torus (z : ι → AddCircle p) :
    invariant G z =
      (Nat.card {f : ι → G // ∀ i j, Commute (f i) (f j)} : ℚ) / Nat.card G := by
  unfold invariant partition
  rw [Nat.card_congr (basedTorusFields G z)]

/-- The trace on `V(Tⁿ)` computes the count for an actual `(n+1)`-torus. -/
theorem torus_state_finrank (k : Type*) [Field k] {n : ℕ} (z : Fin n → AddCircle p) :
    (Module.finrank k (State k G z) : ℚ) =
      (Nat.card {f : Fin (n+1) → G // ∀ i j, Commute (f i) (f j)} : ℚ) / Nat.card G := by
  let := Finite.of_equiv _ (basedTorusFields G z).symm
  let e : (Fin n → AddCircle p) × AddCircle p ≃ₜ (Fin (n+1) → AddCircle p) :=
    ((Homeomorph.refl _).prodCongr (Homeomorph.funUnique (Fin 1) (AddCircle p)).symm).trans
      (Fin.appendHomeomorph n 1)
  rw [← invariant_prod_circle G k z (0 : AddCircle p), invariant_homeomorph G e, invariant_torus]

end Group

section Abelian
variable (G : Type*) [CommGroup G] [Finite G]

/-- For abelian `G` the torus state space has dimension `|G|ⁿ`.
In particular the genus-one ground-state degeneracy is `|G|²`. -/
theorem torus_state_finrank_comm (k : Type*) [Field k] {n : ℕ} (z : Fin n → AddCircle p) :
    Module.finrank k (State k G z) = Nat.card G ^ n := by
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have e := (torusHolonomy (Fin (n+1)) G).symm.trans (commTorusHolonomy (Fin (n+1)) G)
  apply (Nat.cast_injective (R := ℚ))
  rw [torus_state_finrank G k z, Nat.card_congr e, Nat.card_fun, Nat.card_fin,
    pow_succ, Nat.cast_mul, mul_div_cancel_right₀ _ hG]

/-- For abelian `G`, `Z(T³) = |G|²`. -/
theorem invariant_threeTorus_comm (z : Fin 3 → AddCircle p) :
    invariant G z = (Nat.card G : ℚ) ^ 2 := by
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have e := (fundamentalTorus z).monoidHomCongrLeftEquiv.trans (commTorusHolonomy (Fin 3) G)
  unfold invariant partition
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.cast_pow, pow_succ,
    mul_div_cancel_right₀ _ hG]

end Abelian
end CatLib.TQFT.FiniteGauge
