/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:36:02 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.RegularUnit
public import CatLib.FusionCategory.Center.BraidedPairLevel
public import Mathlib.RingTheory.Ideal.GoingUp
public import CatLib.FusionCategory.Indicators.TwistLevelField

/-! # Categorical Cauchy theorem

For a spherical complex fusion category `C`, the prime ideals dividing
`dim(C)` are exactly those dividing `FSexp(C)`. The reverse implication
uses regular indicators in `Z(C)`, so no braiding on `C` is needed.

See Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular categories*,
Theorem 3.9.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical)
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    {q : ℕ} {K : Type*} [CommRing K] [IsDomain K] [CharP K q]
local notation "O" => integralClosure ℤ ℂ

/-- In the braided case, the reduction of the regular indicator detects
`dim(C) ≠ 0` in every characteristic coprime to the exponent. -/
theorem braided_dimension_ne_zero_of_coprime [BraidedCategory C]
    (f : O →+* K) (hq : q.Prime) (co : q.Coprime (frobeniusSchurExponent p hs)) :
    f (sphericalDimensionInteger p) ≠ 0 := by
  cases q with
  | zero => exact (hq.ne_zero rfl).elim
  | succ n =>
    obtain ⟨z,hz,h⟩ := regularIndicator_reduction p hs hq f
    have u := ((regularIndicator_isUnit p hs n co hz).map f).ne_zero
    intro h0
    rw [h0, zero_pow (show n ≠ 0 by have := hq.two_le; omega)] at h
    exact pow_ne_zero _ u h

/-- Cauchy's theorem in residue characteristic `q`. For any specialization
`φ` into a domain, `φ(dim(C)) = 0 ↔ q ∣ FSexp(C)`. -/
theorem categoricalCauchy_reduction (f : O →+* K) (hq : q.Prime) :
    f (sphericalDimensionInteger p) = 0 ↔ q ∣ frobeniusSchurExponent p hs := by
  refine ⟨fun h => by_contra fun nd => ?_, sphericalDimension_eq_zero_of_dvd_exponent p hs f hq⟩
  let := FusionCategory.ofExisting ℂ (Center C)
  let := fusionCategory_center ℂ (Center C)
  let : Finite (SimpleClass (Center (Center C))) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Center C)))
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  let P := r.toBraidingTwist.toPivotal
  have H : P.IsSpherical := r.isSpherical
  have lev : frobeniusSchurExponent P H = frobeniusSchurExponent p hs :=
    braidedPairTwistLevel r P (fun _ => rfl) (centerHopfCharacter_bijective p hs r ht).1
      (ribbonCenterOfSpherical ℂ P H) (centerBraidingTwist_induced P) H
  have sq : sphericalDimensionInteger P = sphericalDimensionInteger p ^ 2 := by
    apply Subtype.ext
    have e := center_ribbon_globalDimension_square p r ht (fun i =>
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm)
    simp only [ribbonTrace_id_eq_pivotalDimension] at e
    exact e
  apply braided_dimension_ne_zero_of_coprime P H f hq
    (by rw [lev]; exact hq.coprime_iff_not_dvd.mpr nd)
  rw [sq, map_pow, h, zero_pow (by decide : 2 ≠ 0)]

/-- A prime ideal of the algebraic integers contains the global dimension
exactly when it contains the Frobenius–Schur exponent. -/
theorem categoricalCauchy (P : Ideal O) [P.IsPrime] :
    sphericalDimensionInteger p ∈ P ↔ (frobeniusSchurExponent p hs : O) ∈ P := by
  let K := O ⧸ P
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hq | hq
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
      map_natCast, CharP.cast_eq_zero_iff K (ringChar K)]
    exact categoricalCauchy_reduction p hs (Ideal.Quotient.mk P) hq
  · have : CharP K 0 := hq ▸ (inferInstance : CharP K (ringChar K))
    let : CharZero K := CharP.charP_to_charZero K
    have bot : P = ⊥ := by
      apply Ideal.eq_bot_of_under_eq_bot (R := ℤ)
      apply eq_bot_iff.mpr
      intro z hz
      have e : Ideal.Quotient.mk P (algebraMap ℤ O z) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
      rw [Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one, map_intCast] at e
      exact (Ideal.mem_bot.mpr (Int.cast_injective (α := K) (e.trans (Int.cast_zero (R := K)).symm)))
    have dn : sphericalDimensionInteger p ≠ 0 :=
      fun e => sphericalGlobalDimension_ne_zero p hs (congrArg Subtype.val e)
    have en : frobeniusSchurExponent p hs ≠ 0 := (ribbonTwistLevel_pos _).ne'
    simp [bot, dn, en]

/-- Equality of prime support descends along the inclusion `R ⊆ O` of any
subalgebra of the algebraic integers, by lying over. -/
theorem primeSupport_descend (R : Subalgebra ℤ O) (x y : R)
    (h : ∀ P : Ideal O, P.IsPrime → ((x : O) ∈ P ↔ (y : O) ∈ P))
    (P : Ideal R) [P.IsPrime] : x ∈ P ↔ y ∈ P := by
  let : Algebra.IsIntegral R O :=
    ⟨fun z => (Algebra.IsIntegral.isIntegral (R := ℤ) z).tower_top⟩
  obtain ⟨Q,hQ,e⟩ := P.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := O)
    (by
      intro z hz
      have a : z = 0 := Subtype.ext (RingHom.mem_ker.mp hz)
      exact a ▸ P.zero_mem)
  rw [← e]
  exact h Q hQ

/-- The algebraic integers in the field generated by `n`-th roots of unity. -/
def cyclotomicIntegers (n : ℕ) : Subalgebra ℤ O where
  carrier := {x | (x : ℂ) ∈ indicatorValueField ℂ n}
  algebraMap_mem' z := by
    change (((algebraMap ℤ O) z : O) : ℂ) ∈ indicatorValueField ℂ n
    simp
  add_mem' ha hb := (indicatorValueField ℂ n).add_mem ha hb
  mul_mem' ha hb := (indicatorValueField ℂ n).mul_mem ha hb

/-- The global dimension as an element of the integer ring of `ℚ(ζ_N)`,
where `N = FSexp(C)`. -/
def cyclotomicDimension : cyclotomicIntegers (frobeniusSchurExponent p hs) :=
  ⟨sphericalDimensionInteger p, by
    let r := ribbonCenterOfSpherical ℂ p hs
    let F := indicatorValueField ℂ (ribbonTwistLevel r)
    change ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 ∈ F
    exact F.sum_mem fun i _ => F.pow_mem (pivotalDimension_mem_twistLevelField p hs r
      (centerBraidingTwist_induced p) ((ribbonTwistLevel_dvd_iff r _).mp (dvd_refl _)) i.rep) 2⟩

/-- The categorical Cauchy theorem in the integer ring of `ℚ(ζ_N)`.
Every prime ideal `P` satisfies `dim(C) ∈ P ↔ N ∈ P`. -/
theorem categoricalCauchy_cyclotomic
    (P : Ideal (cyclotomicIntegers (frobeniusSchurExponent p hs))) [P.IsPrime] :
    cyclotomicDimension p hs ∈ P ↔
      (frobeniusSchurExponent p hs : cyclotomicIntegers (frobeniusSchurExponent p hs)) ∈ P := by
  apply primeSupport_descend
  intro Q hQ
  simpa [cyclotomicDimension] using categoricalCauchy p hs Q

end CatLib
