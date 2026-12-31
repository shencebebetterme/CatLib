/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:07:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArcRepresentatives

/-! # Regular Taylor expansions separate point inertia -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {J k L S E : Type} [Field k] [Field L] [CommRing S] [CommRing E] {p n : ℕ}
local notation "R₀" => MvPolynomial J k
variable {w : J → ℕ} {i : MvPolynomial J k →+* S} {s : S} {b D : MvPolynomial J k}
    {P : Polynomial (MvPolynomial J k)}

/-- After scaling each coefficient by a power of D, the denominator
of the separable equation clears in the integral closure. -/
def Regular (p : ℕ) (i : R₀ →+* S) (D : R₀) (s : S) : Prop :=
  ∀ (w : J → ℕ) (n : ℕ), ∃ (b : R₀) (P : R₀[X]), b ≠ 0 ∧
    eval₂ i (s^(p^n)) P = i b ^ (p^n) * s ∧
    ∀ j < p^n, Clears i D (b^(p^n)) ((numerator p n w i s P).coeff j)

variable [Fact p.Prime] [CharP L p] [Algebra (MvPolynomial J k) L]
    {τ : L →+* Truncated L (p^n)}

theorem Regular.rep (h : Regular p i D s) (hp : 0 < p)
    (inj : Injective (algebraMap R₀ L))
    (t : ∀ a, τ (algebraMap R₀ L a) = cut (p^n) (arc p w (algebraMap R₀ L) a))
    (r : ∀ x, reduce (pow_pos hp n) (τ x) = x) :
    ∃ (m : ℕ) (a : S[X]), ∀ y : S →+* L, y.comp i = algebraMap R₀ L →
      cut (p^n) (a.map y) = ct (p^n) (algebraMap R₀ L D ^ m) * τ (y s) := by
  obtain ⟨b,P,ne,e,c⟩ := h w n
  exact represent hp inj t r ne e c

theorem separate {F : Type} [Field F] (K : Type) [Field K] [Algebra R₀ K] [IsFractionRing R₀ K]
    [Algebra K L] [IsScalarTower R₀ K L] [Algebra.IsSeparable K L]
    (ι : S →+* L) (inj : Injective ι) (e : ι.comp i = algebraMap R₀ L)
    (σ : S →+* S) (com : σ.comp i = i) (y : S →+* F)
    (good : y (i D) ≠ 0) (fixed : y.comp σ = y) {a : S}
    (hs : Regular p i D s) (ha : Regular p i D a)
    (rel : (s - σ s)*a = i b) : b = 0 := by
  by_contra nz
  have base : Injective (algebraMap R₀ L) := by
    rw [IsScalarTower.algebraMap_eq R₀ K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R₀ K)
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨w,n,hw⟩ := arc_detect (Fact.out : p.Prime).one_lt (y.comp i) nz
  obtain ⟨τ,t,r⟩ := lift_arc (L := L) (k := k) K hp w n
  obtain ⟨m,f,hf⟩ := hs.rep hp base t r
  obtain ⟨l,g,hg⟩ := ha.rep hp base t r
  let F := (f - f.map σ) * g
  let B := C (i D ^ (m+l)) * arc p w i b
  have eq : cut (p^n) F = cut (p^n) B := by
    apply reflect_equality inj
    unfold F B
    rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_map,Polynomial.map_mul,map_C,
      map_pow ι,← RingHom.comp_apply ι i,e,← coe_mapRingHom ι,
      ← RingHom.comp_apply (mapRingHom ι),arc_map,e,coe_mapRingHom,
      map_mul (cut _),map_sub (cut _),hf ι e,hf _ (by rw [RingHom.comp_assoc,com,e]),hg ι e,
      map_mul (cut _),← t,← mul_sub,RingHom.comp_apply,← map_sub τ,← map_sub ι,
      mul_mul_mul_comm,← map_mul τ,← map_mul ι,rel,← RingHom.comp_apply ι i,e,
      ← map_mul,← pow_add]
    rfl
  have v := mapped_equality eq y
  unfold F B at v
  rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_map,fixed,sub_self,zero_mul,map_zero,
      Polynomial.map_mul,map_C,map_pow y,map_mul (cut _)] at v
  apply hw
  apply ((pow_ne_zero (m+l) good).isUnit.map (ct (p^n))).mul_left_cancel
  rw [mul_zero]
  rw [← coe_mapRingHom y,← RingHom.comp_apply (mapRingHom y),arc_map] at v
  exact v.symm

end CatLib.Frobenius.External.Companion.Affine.Jets
