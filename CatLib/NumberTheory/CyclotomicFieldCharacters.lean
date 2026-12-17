/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:04:13 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicProjection
public import CatLib.NumberTheory.ComplexEmbeddings
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! # Dirichlet characters of real Galois subfields of a cyclotomic level -/

@[expose] public section
noncomputable section
namespace CatLib
open IntermediateField
open scoped Classical IntermediateField ComplexConjugate

/-- Restriction to a real number field inside the cyclotomic level is a
surjective quotient of the residue unit group. Every complex automorphism
with a given cyclotomic power induces the same element of the quotient. -/
theorem cyclotomic_restriction_to_real_field {N : ℕ} [NeZero N] {ζ : ℂ}
    (prim : IsPrimitiveRoot ζ N) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] [Normal ℚ K] (inc : K ≤ ℚ⟮ζ⟯)
    (real : ∀ x : K, conj (x : ℂ) = x) :
    ∃ φ : (ZMod N)ˣ →* (K ≃ₐ[ℚ] K), Function.Surjective φ ∧ φ (-1)=1 ∧
      ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ), τ ζ=ζ^(u:ZMod N).val →
        ∀ x : K, (φ u x : ℂ) = τ x := by
  let G := K ≃ₐ[ℚ] K
  let R := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℂ) K
  have lift (τ : ℂ ≃ₐ[ℚ] ℂ) (x : K) : (R τ x : ℂ) = τ x :=
    AlgEquiv.restrictNormal_commutes τ K x
  have same (f g : ℂ ≃ₐ[ℚ] ℂ) (h : f ζ = g ζ) : R f = R g := by
    have agree : f.toAlgHom.comp ℚ⟮ζ⟯.val = g.toAlgHom.comp ℚ⟮ζ⟯.val := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      rintro _ ⟨⟩
      exact h
    ext x
    rw [lift,lift]
    exact DFunLike.congr_fun agree ⟨(x : ℂ),inc x.property⟩
  choose γ hγ using fun u : (ZMod N)ˣ =>
    CyclotomicProjection.power_automorphism (NeZero.pos N) (ZMod.val_coe_unit_coprime u).symm
  have power (u : (ZMod N)ˣ) : γ u ζ = ζ^(u:ZMod N).val := hγ u ζ prim.pow_eq_one
  let exp := prim.autToPow ℚ
  have eq_exp (u : (ZMod N)ˣ) : exp (γ u) = u := by
    apply Units.ext
    apply ZMod.val_injective
    exact prim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((prim.autToPow_spec ℚ (γ u)).trans (power u))
  have lifts (f : ℂ ≃ₐ[ℚ] ℂ) : γ (exp f) ζ=f ζ := (power _).trans (prim.autToPow_spec ℚ f)
  let φ : (ZMod N)ˣ →* G := {
    toFun u := R (γ u)
    map_one' := by
      rw [← map_one R]
      apply same
      simpa only [map_one] using lifts 1
    map_mul' a b := by
      rw [← map_mul R]
      apply same
      simpa only [map_mul,eq_exp] using lifts (γ a*γ b) }
  refine ⟨φ,?_,?_,fun u τ h x => ?_⟩
  · intro g
    obtain ⟨τ,ext⟩ := extend_complex_embedding K (K.val.comp g.toAlgHom)
    refine ⟨exp τ, (same _ _ (lifts τ)).trans ?_⟩
    ext x
    exact (lift τ x).trans (ext x)
  · let c := Complex.conjAe.restrictScalars ℚ
    have hζ : γ (-1) ζ = c ζ := by
      rw [power]
      change ζ^(-1 : ZMod N).val = conj ζ
      rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one prim.pow_eq_one (NeZero.ne N))]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ]
      convert prim.pow_eq_one using 2
      cases N with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => rw [ZMod.val_neg_one]
    change R (γ (-1)) = 1
    rw [same _ _ hζ]
    ext x
    exact (lift c x).trans (real x)
  · change (R (γ u) x : ℂ) = τ x
    rw [same _ _ ((power u).trans h.symm),lift]

end CatLib
