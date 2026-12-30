/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:36:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineDegree

/-! # Inertia along curves over finite fields

The defining valuation is on the algebraic closure of the parameter
field. We keep the point upstairs as well as the inertia element.
This allows both imposing relations and testing the resulting kernel
on the very same curves.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension
open IntermediateField

variable {R : Type} [CommRing R] {P : NormalExtension R} {D : R} {a : P.G}

/-- A one-variable function field with finite full field of constants.
No choice of model of the curve enters the definition. -/
def CurveField (K : Type) [Field K] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : Algebra F K),
    (⊤ : IntermediateField F K).FG ∧
    (∃ t : K, Transcendental F t ∧ Algebra.IsAlgebraic (adjoin F {t}) K) ∧
    ∀ z : K, IsAlgebraic F z → z ∈ Set.range (algebraMap F K)

variable (P D) in
def curveInertia : Set P.G :=
  {b | ∃ (K : Type) (_ : Field K) (_ : CurveField K)
      (x : R →+* K) (y : P.S →+* AlgebraicClosure K)
      (v : ValuationSubring (AlgebraicClosure K)) (g : Gal(AlgebraicClosure K/K)),
    x D ≠ 0 ∧ (∀ r, y (algebraMap _ _ r) = algebraMap K _ (x r)) ∧
    v.comap (algebraMap K _) ≠ ⊤ ∧ (∀ z, g z ∈ v ↔ z ∈ v) ∧
    (∀ z ∈ v, v.valuation (g z - z) < 1) ∧ ∀ s, y (b • s) = g (y s)}

def CurveOrders {A : Type} [Group A] (P : NormalExtension R) (D : R)
    (π : P.G →* A) (r : ℕ) : Prop :=
  ∀ b ∈ P.curveInertia D, π (b ^ r) = 1

theorem curve_valuation (m : a ∈ P.curveInertia D) : a ∈ P.valuationInertia D := by
  obtain ⟨K,_,_,x,y,v,g,nz,h,_,u,z,act⟩ := m
  refine ⟨_,inferInstance,y,v,g.toRingEquiv,?_,u,z,act⟩
  rw [h]
  exact (map_ne_zero_iff _ (algebraMap K _).injective).mpr nz

theorem curve_conj (m : a ∈ P.curveInertia D) (b : P.G) :
    b * a * b⁻¹ ∈ P.curveInertia D := by
  obtain ⟨K,f,global,x,y,v,g,nz,h,nt,u,z,act⟩ := m
  refine ⟨K,f,global,x,y.comp (MulSemiringAction.toRingHom _ _ b⁻¹),v,g,nz,fun r => ?_,nt,u,z,fun s => ?_⟩
  · change y (b⁻¹ • algebraMap _ _ r) = _
    rw [P.base,h]
  change y (b⁻¹ • ((b*a*b⁻¹) • s)) = g (y (b⁻¹ • s))
  rw [mul_smul,mul_smul,inv_smul_smul,act]

theorem curve_pow (m : a ∈ P.curveInertia D) (n : ℕ) : a^n ∈ P.curveInertia D := by
  obtain ⟨K,f,global,x,y,v,g,nz,h,nt,u,z,act⟩ := m
  have pres (i : ℕ) (b) : (g^i) b ∈ v ↔ b ∈ v := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',AlgEquiv.mul_apply,u,ih]
  refine ⟨K,f,global,x,y,v,g^n,nz,h,nt,pres _,?_,?_⟩
  · intro b hb
    induction n with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',AlgEquiv.mul_apply,← sub_add_sub_cancel _ ((g^i) b) b]
      exact lt_of_le_of_lt (v.valuation.map_add _ _) (max_lt (z _ ((pres _ _).mpr hb)) ih)
  intro s
  induction n with
  | zero => simp
  | succ i ih => rw [pow_succ',pow_succ' g,mul_smul,act,ih,AlgEquiv.mul_apply]

end NormalExtension
end CatLib.Frobenius.External.Companion.Affine
