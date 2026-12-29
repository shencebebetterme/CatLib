/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:02:06 +08:00
-/
module

public import CatLib.Classification.Modular.GaloisParameters
public import CatLib.NumberTheory.GaloisPower

/-! # Galois orbits with a fixed sign

In a family classified by a primitive root together with a rational
invariant, the latter alone detects conjugacy. For the level-four
rule this invariant is the parity sign, independent of the choice of
orientation of the bracket.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable RibbonRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

namespace FusionTable.RibbonRealization
variable {m : ℕ} {t : FusionTable m} {unit dual} {h : t.Laws unit dual}
universe u v

/-- The same field automorphism must transport all labels. A single
primitive parameter suffices if the remaining invariants are fixed. -/
theorem orbit_iff_of_primitive {n : ℕ} [NeZero n] {I : Type*}
    (root : Modular.{u,v} h → ℂ) (invariant : Modular.{u,v} h → I)
    (prim : ∀ P, IsPrimitiveRoot (root P) n)
    (action : ∀ (P : Modular.{u,v} h) (σ : ℂ ≃+* ℂ), root (P.conjugate σ) = σ (root P))
    (fixed : ∀ (P : Modular.{u,v} h) (σ : ℂ ≃+* ℂ), invariant (P.conjugate σ) = invariant P)
    (lift : ∀ P Q, P.val.ribbon.EquivalentOver ℂ Q.val.ribbon ↔
      root P = root Q ∧ invariant P = invariant Q)
    (P Q : Modular.{u,v} h) :
    (∃ σ, P.val.ribbon.EquivalentOver ℂ (Q.conjugate σ).val.ribbon) ↔
      invariant P = invariant Q := by
  constructor
  · rintro ⟨σ,a⟩
    exact ((lift _ _).mp a).2.trans (fixed Q σ)
  · intro e
    obtain ⟨σ,a⟩ := (prim Q).exists_aut (prim P)
    exact ⟨σ.toRingEquiv,(lift _ _).mpr
      ⟨a.symm.trans (action Q σ.toRingEquiv).symm,e.trans (fixed Q σ.toRingEquiv).symm⟩⟩

end FusionTable.RibbonRealization

namespace LowRankModular
open PrimeModularRule SlTwo.LevelFour

theorem suTwoFour_orbit_iff (P Q : Modular.{1,0} (entry .suTwoFour).laws) :
    (∃ σ, P.val.ribbon.EquivalentOver ℂ (Q.conjugate σ).val.ribbon) ↔
      (ribbonInvariant P.val).2 = (ribbonInvariant Q.val).2 := by
  apply orbit_iff_of_primitive (n := 12) (fun X : Modular.{1,0} (entry .suTwoFour).laws => (ribbonInvariant X.val).1)
    (fun X => (ribbonInvariant X.val).2)
  · intro X
    exact (ribbon_classification.allowed X.val).1
  · intro X σ
    exact congrArg Prod.fst (ribbonInvariant_conjugate X.val σ)
  · intro X σ
    have e := congrArg Prod.snd (ribbonInvariant_conjugate X.val σ)
    exact e
  · intro X Y
    exact (ribbon_classification.equiv_iff X.val Y.val).trans Prod.ext_iff

theorem suTwoFour_orbits : EntryOrbits (entry .suTwoFour) {4} {4,4} := by
  refine EntryOrbits.of_sign (entryCounts_prime .suTwoFour) (by decide)
    (fun P => (ribbonInvariant P.val).2) (fun P => (ribbon_classification.allowed P.val).2)
    ?_ suTwoFour_orbit_iff
  intro P Q
  exact (ribbon_classification.equiv_iff P.val Q.val).trans (Prod.ext_iff.trans
    (and_congr_left' (braided_classification.equiv_iff P.val.toBraidedRealization
      Q.val.toBraidedRealization).symm))

end LowRankModular
end CatLib
