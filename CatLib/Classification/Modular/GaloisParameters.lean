/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:00:46 +08:00
-/
module

public import CatLib.Classification.Modular.GaloisEntry
public import CatLib.Classification.Modular.PrimeCounts
public import CatLib.Models.SlTwo.EvenTransport
public import CatLib.NumberTheory.PrimitiveAutomorphism

/-! # Transitive Galois families detected by one primitive twist

The order of the distinguished twist can vary with the level. We
use all primitive roots of that order, including the level-seven
adjoint rule whose conductor is composite.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory FusionTable FusionCenter PrimeModularRule SlTwo SU2
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

/-- A primitive twist distinguishing ribbon classes implies transitivity
on both ribbon and braided classes. -/
theorem EntryOrbits.of_primitive {a : Entry} {b r : ℕ}
    (counts : entryCounts a = (b,r)) (hb : 0 < b) (hr : 0 < r)
    {n : ℕ} [NeZero n] (i : Fin a.rank)
    (primitive : ∀ P : RibbonRealization.Modular.{1,0} a.laws,
      IsPrimitiveRoot (twistScalar ℂ P.val.ribbon (P.val.labels i)) n)
    (lift : ∀ P Q : RibbonRealization.Modular.{1,0} a.laws,
      twistScalar ℂ P.val.ribbon (P.val.labels i) = twistScalar ℂ Q.val.ribbon (Q.val.labels i) →
      P.val.ribbon.EquivalentOver ℂ Q.val.ribbon) :
    EntryOrbits a {b} {r} := by
  refine EntryOrbits.single counts hb hr fun P Q => ?_
  obtain ⟨σ,h⟩ := (primitive Q).exists_aut (primitive P)
  exact ⟨σ.toRingEquiv,lift P (Q.conjugate σ.toRingEquiv)
    (h.symm.trans (Q.val.conjugate_twistScalar σ.toRingEquiv i).symm)⟩

theorem fibonacci_orbits : EntryOrbits (entry .fibonacci) {4} {4} := by
  refine EntryOrbits.of_primitive (n := 5) (entryCounts_prime .fibonacci)
    (by decide) (by decide) (1 : Fin 2) ?_ ?_
  · intro P
    exact Fibonacci.ribbon_classification.allowed P.val
  · intro P Q
    exact (Fibonacci.ribbon_classification.equiv_iff P.val Q.val).mpr

theorem adjointThreeFour_orbits : EntryOrbits (entry .adjointThreeFour) {6} {6} := by
  refine EntryOrbits.of_primitive (n := 7) (entryCounts_prime .adjointThreeFour)
    (by decide) (by decide) (3 : Fin 5) ?_ ?_
  · intro P
    exact AdjointThreeFour.ribbon_classification.allowed P.val
  · intro P Q
    exact (AdjointThreeFour.ribbon_classification.equiv_iff P.val Q.val).mpr

theorem adjoint_orbits {a : Entry} {b r ℓ : ℕ}
    (counts : entryCounts a = (b,r)) (hb : 0 < b) (hr : 0 < r)
    (e : Relabels a.table (evenTable ℓ)) (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ) :
    EntryOrbits a {b} {r} := by
  let i : Fin (ℓ/2+1) := ⟨1,by omega⟩
  refine EntryOrbits.of_primitive (n := ℓ+2) counts hb hr (e.symm.choose i) ?_ ?_
  · intro P
    let A := P.val.relabel (evenTable_laws ℓ) e
    exact even_twist_two_primitive odd pos A.labels A.table_eq A.ribbon
  · intro P Q z
    let A := P.val.relabel (evenTable_laws ℓ) e
    let B := Q.val.relabel (evenTable_laws ℓ) e
    exact (RibbonRealization.ribbonSetoid_iff A B).mpr
      ((even_ribbon_iff_twist_two odd pos A.labels A.table_eq B.labels B.table_eq
        A.ribbon B.ribbon).mpr z)

theorem adjointFive_orbits : EntryOrbits (entry .adjointFive) {6} {6} :=
  adjoint_orbits (entryCounts_prime .adjointFive) (by decide) (by decide)
    adjointFive_even (by decide) (by decide)

theorem adjointSeven_orbits : EntryOrbits (entry .adjointSeven) {6} {6} :=
  adjoint_orbits (entryCounts_prime .adjointSeven) (by decide) (by decide)
    adjointSeven_even (by decide) (by decide)

theorem adjointNine_orbits : EntryOrbits (entry .adjointNine) {10} {10} :=
  adjoint_orbits (entryCounts_prime .adjointNine) (by decide) (by decide)
    adjointNine_even (by decide) (by decide)

end CatLib.LowRankModular
