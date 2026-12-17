/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:00:59 +08:00
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! # Finite generation of the group of S-units

The logarithms of the discrete valuations at `S` give a homomorphism
`O_Sˣ → ℤ^S` whose kernel is the image of `Oˣ`. This proves finite
generation for every finite `S` when the original unit group is finitely
generated. For number fields this last hypothesis is Dirichlet's theorem.

See Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular
categories*, §§3.2 and 4.
-/

@[expose] public section
noncomputable section
open IsDedekindDomain NumberField
namespace CatLib
namespace SUnits
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set (HeightOneSpectrum R)) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The integral unit `a` as an `S`-unit of the fraction field. -/
def inclusion : Rˣ →* S.unit K where
  toFun a := ⟨Units.map (algebraMap R K).toMonoidHom a,by
    intro v _
    change v.valuation K (algebraMap R K a.val) = 1
    rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact fun h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h a.isUnit)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)

/-- The integer exponents of an `S`-unit at the allowed places. -/
def exponents : Additive (S.unit K) →ₗ[ℤ] (S → ℤ) :=
  AddMonoidHom.toIntLinearMap {
    toFun u v := WithZero.log (v.val.valuation K (u.toMul.val.val : K))
    map_zero' := by
      funext v
      change WithZero.log (v.val.valuation K 1) = 0
      rw [map_one,WithZero.log_one]
    map_add' := by
      intro u w
      funext v
      change WithZero.log (v.val.valuation K (u.toMul.val.val * w.toMul.val.val)) = _ + _
      rw [map_mul, WithZero.log_mul (by simp) (by simp)] }

/-- A unit with trivial exponents at every place in `S` already comes from `Rˣ`. -/
theorem ker_exponents :
    LinearMap.ker (exponents S K) =
      LinearMap.range (inclusion S K).toAdditive.toIntLinearMap := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hx
    have all (v : HeightOneSpectrum R) : v.valuation K x.toMul.val.val = 1 := by
      by_cases hv : v ∈ S
      · have e : WithZero.log (v.valuation K x.toMul.val.val) = 0 := congrFun hx ⟨v,hv⟩
        rw [← WithZero.exp_log (by simp : v.valuation K x.toMul.val.val ≠ 0),e,WithZero.exp_zero]
      exact S.unit_valuation_eq_one K x.toMul hv
    obtain ⟨a,ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x.toMul.val.val
      (fun v => (all v).le)
    obtain ⟨b,hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (x.toMul.val.val)⁻¹
      (R := R) (fun v => by rw [map_inv₀,all,inv_one])
    have ab : a * b = 1 := (IsFractionRing.injective R K) (by rw [map_mul,ha,hb,
      mul_inv_cancel₀ x.toMul.val.ne_zero,map_one])
    refine ⟨Additive.ofMul (⟨a,b,ab,mul_comm b a |>.trans ab⟩ : Rˣ),?_⟩
    exact Additive.toMul.injective (Subtype.ext (Units.ext ha))
  · rintro ⟨a,rfl⟩
    funext v
    change WithZero.log (v.val.valuation K (algebraMap R K a.toMul.val)) = 0
    rw [← WithZero.log_one (M := ℤ)]
    apply congrArg WithZero.log
    rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact fun h => v.val.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h a.toMul.isUnit)

/-- Finite generation of `Rˣ` implies finite generation of `O_Sˣ` for finite `S`. -/
theorem finite_generation [Module.Finite ℤ (Additive Rˣ)] (hS : S.Finite) :
    Module.Finite ℤ (Additive (S.unit K)) := by
  let := hS.fintype
  rw [Module.finite_def]
  apply Submodule.fg_of_fg_map_of_fg_inf_ker (exponents S K)
  · exact IsNoetherian.noetherian _
  · rw [inf_of_le_right le_top,ker_exponents,← Submodule.map_top]
    exact (Module.Finite.fg_top).map _

/-- Every number field has a finitely generated group of `S`-units for each
finite set of finite places. -/
theorem fg (L : Type*) [Field L] [NumberField L] {T : Set (HeightOneSpectrum (𝓞 L))}
    (hT : T.Finite) : Group.FG (T.unit L) := by
  rw [GroupFG.iff_add_fg,← Module.Finite.iff_addGroup_fg]
  exact finite_generation T L hT

end SUnits
end CatLib
