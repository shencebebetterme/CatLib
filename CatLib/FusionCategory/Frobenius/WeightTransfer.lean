/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:37:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BalancedOperators

/-! # Transferring weights across a single rotation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Spectrum

variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E] {S : End ℂ V} {T : End ℂ W} {R : End ℂ E}
    {a b : ℂ} {x : V} {y : W}

open Regular
variable {G : Type} [Group G] {ρ : Representation ℂ G V}
    {ℓ p r : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

def atOne (ρ : Representation ℂ G V) : End ℂ (imageAlgebra ρ) →ₗ[ℂ] End ℂ V :=
  (imageAlgebra ρ).val.toLinearMap.comp (LinearMap.applyₗ (R := ℂ) (1 : imageAlgebra ρ))

theorem atOne_one : atOne ρ 1 = 1 := rfl

theorem atOne_left (g : G) : atOne ρ (lhs ρ g) = ρ g := by
  change ρ g * 1 = _
  exact mul_one _

theorem atOne_right (g : G) : atOne ρ (rhs ρ g) = ρ g⁻¹ := by
  change 1 * ρ g⁻¹ = _
  exact one_mul _

theorem left_avoids (h : Avoids κ p ρ) : Avoids κ p (lhs ρ) := by
  intro x s
  have m : ρ x = 1 := by
    apply h
    intro f
    simpa only [LinearMap.comp_apply,atOne_one,atOne_left] using s (f.comp (atOne ρ))
  apply LinearMap.ext
  intro X
  exact Subtype.ext (by rw [left_apply,m,one_mul]; rfl)

theorem right_avoids (h : Avoids κ p ρ) : Avoids κ p (rhs ρ) := by
  intro x s
  have m : ρ x⁻¹ = 1 := by
    apply h
    intro f
    simpa only [LinearMap.comp_apply,atOne_one,atOne_right,inv_pow] using s (f.comp (atOne ρ))
  apply LinearMap.ext
  intro X
  exact Subtype.ext (by rw [right_apply,m,mul_one]; rfl)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

def pair (ρ : Representation ℂ G V) (x y : G) : Representation ℂ FreePair V :=
  ρ.comp (evaluate x y).toMonoidHom

@[simp] theorem pair_apply (ρ : Representation ℂ G V) (x y : G) (z : FreePair) :
    pair ρ x y z = ρ (evaluate x y z) := rfl

variable [FiniteDimensional ℂ V]

/-- An equality for arbitrary frames, with no purity assumption on the two frames. -/
theorem transfer {x y : G} {f : FreePair} {L : End ℂ V} (u : IsUnit L)
    (c : PlaceContinuous κ.toRingHom ρ) (h : Avoids κ p ρ)
    (s : (pair ρ x y).IsSemisimpleRepresentation) (w : WeightedWord κ p r f)
    (t : x^r = 1) (z : y^r = 1) (a : Commute (ρ x) L)
    (b : Commute (ρ y) (ρ (evaluate x y f) * L)) :
    radial (ρ (evaluate x y f) * L) = radial L := by
  obtain ⟨L,rfl⟩ := u
  have d : PlaceContinuous κ.toRingHom (pair ρ x y) := c.comp (evaluate x y).continuous
  have m : Avoids κ p (pair ρ x y) := h.pull (evaluate x y).toMonoidHom
  obtain ⟨v,e,i,j,_⟩ := Regular.bounds (L := L) w d (left_avoids m) (right_avoids m)
    (by rw [pair_apply,evaluate_first,← map_pow,t,map_one])
    (by rw [pair_apply,evaluate_second,← map_pow,z,map_one])
    (by rw [pair_apply,evaluate_first]; exact a.symm)
    (by rw [pair_apply,pair_apply,evaluate_second]; exact b.symm)
  exact equal_of_balanced s e i j

end Spectrum

end CatLib.Frobenius.Growth
