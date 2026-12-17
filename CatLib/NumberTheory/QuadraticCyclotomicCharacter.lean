/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:08:46 +08:00
-/
module

public import CatLib.NumberTheory.RealCyclotomicQuotient
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic

/-! # The even Dirichlet character cutting out a real quadratic subfield -/

@[expose] public section
noncomputable section
namespace CatLib
open Complex IntermediateField
open scoped IntermediateField

/-- Raising the standard primitive root to a residue gives the standard
additive character at that residue. -/
theorem stdAddChar_pow_val {N : ℕ} [NeZero N] (a : ZMod N) :
    ZMod.stdAddChar (1:ZMod N)^a.val=ZMod.stdAddChar a := by
  rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

/-- The value of the standard additive character at one is a primitive
root of unity of exact order `N`. -/
theorem stdAddChar_one_primitive (N : ℕ) [NeZero N] :
    IsPrimitiveRoot (ZMod.stdAddChar (1:ZMod N)) N := by
  constructor
  · rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]
  · intro l h
    apply (ZMod.natCast_eq_zero_iff l N).mp
    apply ZMod.injective_stdAddChar
    simpa only [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,AddChar.map_zero_eq_one] using h

private theorem equal_on_simple {x : ℂ} (f g : ℂ ≃ₐ[ℚ] ℂ) (eq : f x=g x)
    {z : ℂ} (mem : z∈ℚ⟮x⟯) : f z=g z := by
  have hom : f.toAlgHom.comp ℚ⟮x⟯.val = g.toAlgHom.comp ℚ⟮x⟯.val := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    rintro y (rfl : y=x)
    exact eq
  exact DFunLike.congr_fun hom ⟨z,mem⟩

/-- The quadratic character associated to `K=ℚ(√m)` in the real part of the
level-`N` cyclotomic field. Its sign describes the action on the whole field;
its value on the power of any absolute automorphism describes the conjugate
of the radical. -/
theorem quadratic_character_of_cyclotomic {N m : ℕ} [NeZero N]
    {K : IntermediateField ℚ ℂ} (rank : Module.finrank ℚ K=2) (hm : 0<m)
    (mem : (Real.sqrt m:ℂ)∈K) (τ : ℂ ≃ₐ[ℚ] ℂ) (flip : τ (Real.sqrt m:ℂ)= -(Real.sqrt m:ℂ))
    (level : K≤ℚ⟮ZMod.stdAddChar (1:ZMod N)⟯) (σ : (ZMod N)ˣ → ℂ ≃+* ℂ)
    (power : ∀ u : (ZMod N)ˣ, σ u (ZMod.stdAddChar (1:ZMod N)) =
      ZMod.stdAddChar (1:ZMod N)^(u:ZMod N).val) :
    ∃ ξ : DirichletCharacter ℂ N, ξ.IsQuadratic ∧ ξ.Even ∧
      (∀ u : (ZMod N)ˣ, (ξ u=1 ∧ ∀ z∈K, σ u z=z) ∨
        (ξ u= -1 ∧ ∀ z∈K, σ u z=τ z)) ∧
      ∀ f : ℂ ≃ₐ[ℚ] ℂ, ∃ u : (ZMod N)ˣ,
        f (ZMod.stdAddChar (1:ZMod N))=ZMod.stdAddChar (u:ZMod N) ∧
        f (Real.sqrt m:ℂ)=ξ u*(Real.sqrt m:ℂ) := by
  classical
  let ζ := ZMod.stdAddChar (1:ZMod N)
  let r := (Real.sqrt m:ℂ)
  have nz : r≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  have square : r^2=(m:ℂ) := by dsimp [r]; exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg m : (0:ℝ)≤m)
  have signs (f : ℂ ≃ₐ[ℚ] ℂ) : f r=r ∨ f r= -r := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [←map_pow,square,map_natCast]
  let ratio : (ℂ ≃ₐ[ℚ] ℂ) →* ℂ := {
    toFun f := f r/r
    map_one' := div_self nz
    map_mul' f g := by
      change f (g r)/r=(f r/r)*(g r/r)
      rcases signs g with h|h <;> rw [h] <;> simp [div_self nz,neg_div] }
  let ρ := ratio.toHomUnits
  have det (f g : ℂ ≃ₐ[ℚ] ℂ) (eq : f r=g r) : ρ f=ρ g := Units.ext (congrArg (· /r) eq)
  have prim := stdAddChar_one_primitive N
  obtain ⟨φ,_,even,act⟩ := quotient_of_real_cyclotomic_generator prim (Real.sqrt m) (level mem)
    (fun u => (σ u).toRatAlgEquiv) power ρ det
  let ξ := MulChar.ofUnitHom (ρ.range.subtype.comp φ)
  have val (u : (ZMod N)ˣ) : ξ u=σ u r/r := by
    rw [show ξ u=_ from MulChar.ofUnitHom_coe _ u]
    change ((φ u).val:ℂ)=_
    rw [act]; rfl
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (by omega)
  have inc : ℚ⟮r⟯≤K := adjoin_simple_le_iff.mpr mem
  let : FiniteDimensional ℚ ℚ⟮r⟯ := FiniteDimensional.of_injective (inclusion inc).toLinearMap (inclusion inc).injective
  have full : ℚ⟮r⟯=K := by
    apply eq_of_le_of_finrank_le inc
    rw [rank]
    have pos := Module.finrank_pos (R:=ℚ) (M:=ℚ⟮r⟯)
    by_contra! small
    have one : Module.finrank ℚ ℚ⟮r⟯=1 := by omega
    obtain ⟨a,ha⟩ := (finrank_adjoin_simple_eq_one_iff.mp one : r∈(⊥ : IntermediateField ℚ ℂ))
    have fixed : τ r=r := by rw [←ha]; exact τ.commutes a
    have bad : -r=r := flip.symm.trans fixed
    exact nz (by linear_combination -(1/2:ℂ)*bad)
  have both (u : (ZMod N)ˣ) : (ξ u=1 ∧ ∀ z∈K, σ u z=z) ∨
        (ξ u= -1 ∧ ∀ z∈K, σ u z=τ z) := by
    rcases signs (σ u).toRatAlgEquiv with pos|neg
    · exact Or.inl ⟨by rw [val]; change (σ u).toRatAlgEquiv r / r=1; rw [pos,div_self nz],
        fun z hz => equal_on_simple (σ u).toRatAlgEquiv 1 pos (full ▸ hz)⟩
    · exact Or.inr ⟨by rw [val]; change (σ u).toRatAlgEquiv r / r= -1; rw [neg,neg_div,div_self nz],
        fun z hz => equal_on_simple _ τ (neg.trans flip.symm) (full ▸ hz)⟩
  refine ⟨ξ,?_,?_,both,?_⟩
  · intro x
    by_cases unit : IsUnit x
    · obtain ⟨u,rfl⟩ := unit
      exact Or.inr ((both u).imp And.left And.left)
    · exact Or.inl (ξ.map_nonunit unit)
  · change ξ ((-1:(ZMod N)ˣ):ZMod N)=1
    rw [show ξ ((-1:(ZMod N)ˣ):ZMod N)=_ from MulChar.ofUnitHom_coe _ _]
    change ((φ (-1)).val:ℂ)=1
    rw [even]; rfl
  · intro f
    let u := prim.autToPow ℚ f
    have onRoot : σ u ζ=f ζ := (power u).trans (prim.autToPow_spec ℚ f)
    refine ⟨u,(prim.autToPow_spec ℚ f).symm.trans (stdAddChar_pow_val _),?_⟩
    rw [val,div_mul_cancel₀ _ nz]
    exact (equal_on_simple (σ u).toRatAlgEquiv f onRoot (level mem)).symm

end CatLib
