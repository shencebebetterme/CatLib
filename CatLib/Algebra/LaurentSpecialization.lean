/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:34:55 +08:00
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Nonvanishing of Laurent polynomials under specialization
-/

@[expose] public section
noncomputable section
namespace LaurentPolynomial
open Filter
variable {K : Type*} [Field K]

/-- A nonzero Laurent polynomial can vanish at only finitely many units. -/
theorem eventually_eval₂_ne_zero {P : K[T;T⁻¹]} (hP : P ≠ 0) :
    ∀ᶠ a : Kˣ in cofinite, eval₂ (RingHom.id K) a P ≠ 0 := by
  classical
  obtain ⟨n,p,hp⟩ := P.exists_T_pow
  have hn : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp
    exact (mul_ne_zero hP (isUnit_T (n : ℤ)).ne_zero) hp.symm
  have hf := p.roots.toFinset.finite_toSet.preimage Units.val_injective.injOn
  filter_upwards [hf.eventually_cofinite_notMem] with a ha he
  apply ha
  change (a : K) ∈ p.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot.def,
    ← Polynomial.eval₂_id, ← eval₂_toLaurent, hp, map_mul, he, zero_mul]

/-- A cofinite condition holds uniformly over primitive roots of large order,
including roots in positive characteristic whenever they exist. -/
theorem _root_.Filter.Eventually.isPrimitiveRoot {M : Type*} [CommMonoid M]
    {P : M → Prop} (h : ∀ᶠ a in cofinite, P a) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ a, IsPrimitiveRoot a m → P a := by
  obtain ⟨n,hn⟩ := ((eventually_cofinite.mp h).image orderOf).bddAbove
  refine ⟨n+1, fun m hm a ha => Classical.byContradiction fun h' => ?_⟩
  have hle : orderOf a ≤ n := hn ⟨a,h',rfl⟩
  exact Nat.not_lt_of_ge (ha.eq_orderOf.le.trans hle) hm

open scoped Polynomial

variable {k : Type*} [Field k]

/-- A Laurent polynomial algebra in one variable over a field is Noetherian. -/
theorem isNoetherianRing (k : Type*) [Field k] : IsNoetherianRing k[T;T⁻¹] :=
  IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : k[X])) _
    Polynomial.isNoetherianRing

/-- Every positive integer acts by a unit in characteristic zero. -/
theorem isUnit_natCast [CharZero k] {m : ℕ} (hm : 0 < m) : IsUnit (m : k[T;T⁻¹]) := by
  simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne' : (m : k) ≠ 0)).map
    (C : k →+* k[T;T⁻¹])

end LaurentPolynomial
