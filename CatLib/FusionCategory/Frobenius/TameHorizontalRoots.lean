/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:20:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HorizontalOrbitTrace

/-! # Finite covers unramified away from three marked points -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


variable [Finite G] [IsAlgClosed k] [CharZero k]

theorem tame_root (gal : Over ρ (fixedField k (pt t))) (ne : t ≠ 0)
    (pos : 0 < m) (pow : ∀ g : G, g ^ m = 1) (root : y ^ m = t) : Kummer k ρ y := by
  intro U cc v g a
  have c : constants k U := cc
  have s : U.valuation t < 1 := by
    rw [← root,map_pow]
    exact pow_lt_one₀ zero_le v pos.ne'
  let H := keeps ρ (pt y)
  have units : ManyUnits (ρ.comp H.subtype) U :=
    (c.divisor s).many (fun d b => gal.constants d b.val)
  have scale := horizontal_scales gal c s pos (fun i _ => pow i) root ne
  have n : U.valuation (m:N) = 1 := by
    simpa using c.val (show (m:k) ≠ 0 from Nat.cast_ne_zero.mpr pos.ne')
  have eq : (ρ.comp H.subtype) g = 1 :=
    finite_trivial (fun _ h => scale.strict units a h) (show g^m = 1 from
      Subtype.ext (pow g.val)) n
  exact Subtype.ext (gal.faithful (eq.trans (map_one ρ).symm))

variable {p : ℕ} [Fact p.Prime] [CharP (ResidueField V) p] [Infinite (ResidueField V)]

/-- The roots of the first two parameters also supply the root at infinity. -/
theorem layer (gal : Over ρ (fixedField k (pt x))) (tr : Transcendental k x)
    (gauss : Gauss V W (pt x)) (pos : 0 < m) (cop : ¬ p ∣ m)
    (pow : ∀ g : G, g ^ m = 1) (left : y ^ m = x) (right : u ^ m = 1-x)
    (openSet : ∀ U : ValuationSubring N, constants k U → U.valuation x = 1 →
      U.valuation (1-x) = 1 → Distinct ρ U) :
    Layer V W ρ x := by
  have := gauss.characteristic (p := p)
  have := gal.algebraic
  refine ⟨gal,tr,gauss,distinct_of_power (p := p) gal.faithful (gauss.scales gal.constants)
    (gauss.constants gal.constants) (fun g _ => ⟨m,pow g,cop⟩),openSet,?_⟩
  intro t c
  have g : Over ρ (fixedField k (pt t)) := by rw [← c.field]; exact gal
  have ne : t ≠ 0 := fun z => c.trans tr (by rw [z]; exact isAlgebraic_zero)
  have r : ∃ v, v ^ m = t := by
    cases c
    · exact ⟨y,left⟩
    · exact ⟨u,right⟩
    exact ⟨y⁻¹,by rw [inv_pow,left]⟩
  obtain ⟨v,h⟩ := r
  exact ⟨m,v,pos,h,tame_root g ne pos pow h⟩

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
