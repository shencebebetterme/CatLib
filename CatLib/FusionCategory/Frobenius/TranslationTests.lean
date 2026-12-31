/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:31:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DifferencesOpen
public import CatLib.FusionCategory.Frobenius.RootTests

/-! # Extending an intermediate quotient through zero sum -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Mixed IsLocalRing
variable {N G Q : Type} [Field N] [Algebra ℂ N] [Group G] [Group Q]
    {V : ValuationSubring ℂ} {W : ValuationSubring N} {z : Fin n → N}
    {ρ : G →* RingAut N} {d : G →* Q} {i : Fin n}
    {C : Subcover ℂ ρ d} {v : Fin n → C.L}
    (eq : ∀ j, C.i (v j) = separated i z j)
    (gal : Over ρ (fixedField ℂ z)) (ind : AlgebraicIndependent ℂ z)
    (nz : (n : ResidueField V) ≠ 0)
    (gauss : Gauss V W z) (vert : Distinct ρ W)
    (sum : ∃ U, Divisor v (X i : MvPolynomial (Fin n) ℂ) U ∧ Distinct C.τ U)
    (free : ∀ U : ValuationSubring N, (∀ c, algebraMap ℂ N c ∈ U) →
      (∀ b, U.valuation (form z b) = 1) → Distinct ρ U)

/-- Interior inertia is tested without requiring the sum to be a unit. -/
def InteriorFree (V : ValuationSubring ℂ) (z : Fin n → N) (ρ : G →* RingAut N)
    (d : G →* Q) : Prop :=
  ∀ D : Subring N, (∀ c, scalar V N c ∈ D) → (∀ j, z j ∈ D) →
    (∀ j h, j ≠ h → (z j - z h)⁻¹ ∈ D) → integralRing D ≤ D →
    ∀ (E : Type) [Field E] (ψ : D →+* E) (g : G),
      (∀ a b : D, ρ g a.val = b.val → ψ a = ψ b) → d g = 1

include eq gal ind nz gauss vert sum free

theorem translation_tests [Finite G] :
    ∃ D, Mixed.Tests V v C.τ D (differences i V) (W.comap C.i) := by
  have a := separated_independent i ind (nonzero_nat nz)
  have g : Over ρ (fixedField ℂ (separated i z)) := by
    rw [separated_field i z (nonzero_nat nz)]
    exact gal
  have u : (W.comap C.i).valuation (atVars V v (differences i V)) = 1 := by
    have m := (W.comap C.i).valuation_le_one_iff (atVars V v (differences i V))
    apply (m.mpr ((C.gauss eq (separated_gauss i gauss nz)).integral _)).eq_of_not_lt
    rw [small_preimage,← evaluate_map,C.eval eq,evaluate_map,difference_unit gauss nz]
    exact lt_irrefl _
  obtain ⟨D,t⟩ := difference_open i (C.independent eq a)
    ((W.comap C.i).valuation.ne_zero_iff.mp (u.trans_ne one_ne_zero))
  refine ⟨D,C.galois g eq,C.independent eq a,t,C.gauss eq (separated_gauss i gauss nz),
    u,C.distinct vert,fun q pr nd => ?_⟩
  by_cases m : q ∣ X i
  · have h := pr.irreducible.associated_of_dvd X_prime.irreducible m
    obtain ⟨U,s,b⟩ := sum
    exact ⟨U,⟨pr,s.mem,fun f => (s.small f).trans h.dvd_iff_dvd_left.symm⟩,b⟩
  obtain ⟨U,t⟩ := divisor_exists a pr
  have sc (c : ℂ) : algebraMap ℂ N c ∈ U := by
    rw [← aeval_C (separated i z) c]
    exact t.mem _
  exact ⟨_,C.divisor eq t,C.distinct (free U sc (differences_at t nd m))⟩

theorem translation_free [Finite G] [Infinite (ResidueField V)] :
    InteriorFree V z ρ d := by
  obtain ⟨D,t⟩ := translation_tests eq gal ind nz gauss vert sum free
  intro B sc co inv closed E _ ψ g h
  have le : D ≤ B.comap C.i := by
    obtain ⟨u,e,r⟩ := t.chart.unit
    apply r.contains (poly_le (fun c => sc c) (fun j => ?_))
    · change C.i (u⁻¹).val ∈ B
      change u.val = atVars V v (differences i V) at e
      rw [Units.val_inv_eq_inv_val,map_inv₀,e,← evaluate_map,C.eval eq,evaluate_map]
      exact differences_regular i inv
    change C.i (v j) ∈ B
    rw [eq]
    exact separated_mem _ _ co _
  exact C.inert vert t (fun _ m => le m) closed ψ g h

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
