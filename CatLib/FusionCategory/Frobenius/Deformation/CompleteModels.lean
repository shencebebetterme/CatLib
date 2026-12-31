/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:33:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.HorizontalBranch

/-! # Complete arithmetic models through a prescribed closed point
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000


open IsLocalRing AdicCompletion

theorem complete_model {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.FiniteType ℤ A] {m : Ideal A} (hm : m.IsMaximal) {n : ℕ} (d : n < m.height) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
      (_ : IsAdicComplete (maximalIdeal R) R) (_ : Finite (ResidueField R))
      (f : A →+* R) (p : Ideal R) (_ : p.IsPrime),
      m.map f = maximalIdeal R ∧ (∀ k : ℕ, k ≠ 0 → (k : R) ∉ p) ∧
      n < (maximalIdeal (R ⧸ p)).height := by
  have := Algebra.FiniteType.isNoetherianRing ℤ A
  let R := AdicCompletion m A
  let f := algebraMap A R
  have t := m.fg_of_isNoetherianRing
  have := completion_noetherian m
  have u : (m.map f).IsMaximal := isMaximal_map_of_le m m le_rfl t
  have : IsAdicComplete (m.map f) R := isAdicComplete_self m t
  have : IsLocalRing R := isLocalRing_of_isAdicComplete_maximal (m.map f)
  have e := eq_maximalIdeal u
  have : IsAdicComplete (maximalIdeal R) R := e ▸ ‹IsAdicComplete (m.map f) R›
  have : Finite (ResidueField R) := by
    change Finite (R ⧸ maximalIdeal R)
    rw [← e,← ker_evalOneₐ_eq_map m t]
    have := finite_closed m
    exact Finite.of_injective _ (RingHom.quotientKerEquivOfSurjective
      (f := (evalOneₐ m).toRingHom) (evalOneₐ_surjective m)).injective
  have : (maximalIdeal R).LiesOver m := ⟨hm.eq_of_le (Ideal.IsPrime.ne_top
    (Ideal.comap_isPrime f (maximalIdeal R))) (by rw [← e]; exact Ideal.le_comap_map)⟩
  have z : ((n+1 : ℕ) : ℕ∞) ≤ m.height := by
    rw [Nat.cast_succ,ENat.add_one_le_iff (ENat.natCast_ne_top n)]
    exact d
  obtain ⟨p,hp,w,_,v⟩ := horizontal (maximalIdeal R) z
  refine ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,f,p,hp,e,?_,?_⟩
  · intro k nk hk
    have a : (k : A) ∈ p.under A := show f (k : A) ∈ p from by rwa [map_natCast]
    rw [← w.over,Ideal.mem_bot] at a
    exact Nat.cast_ne_zero.mpr nk a
  · rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
      Nat.cast_succ,ENat.add_one_le_iff (ENat.natCast_ne_top n)] at v
    exact v

end CatLib.Frobenius.Deformation
