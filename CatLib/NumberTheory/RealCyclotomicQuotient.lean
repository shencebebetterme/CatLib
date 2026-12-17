/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:04:44 +08:00
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! # Real cyclotomic quotients of the group of complex automorphisms -/

@[expose] public section
noncomputable section
namespace CatLib
open Complex IntermediateField
open scoped IntermediateField ComplexConjugate

/-- The action on a real cyclotomic element factors surjectively through
the units of its level. The level automorphisms `σ` need only induce the
correct power on one primitive root, and need not form a group on all of `ℂ`. -/
theorem quotient_of_real_cyclotomic_generator {N : ℕ} [NeZero N] {ζ : ℂ}
    (prim : IsPrimitiveRoot ζ N) (d : ℝ) (mem : (d:ℂ)∈ℚ⟮ζ⟯)
    (σ : (ZMod N)ˣ → ℂ ≃ₐ[ℚ] ℂ)
    (power : ∀ u, σ u ζ=ζ^(u:ZMod N).val)
    {G : Type*} [Group G] (ρ : (ℂ ≃ₐ[ℚ] ℂ) →* G)
    (detect : ∀ f g : ℂ ≃ₐ[ℚ] ℂ, f (d:ℂ)=g (d:ℂ) → ρ f=ρ g) :
    ∃ φ : (ZMod N)ˣ →* ρ.range, Function.Surjective φ ∧ φ (-1)=1 ∧
      ∀ u,(φ u).val=ρ (σ u) := by
  classical
  have same (f g : ℂ ≃ₐ[ℚ] ℂ) (hζ : f ζ=g ζ) : ρ f=ρ g := by
    apply detect
    have eq : f.toAlgHom.comp ℚ⟮ζ⟯.val = g.toAlgHom.comp ℚ⟮ζ⟯.val := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact hζ
    exact DFunLike.congr_fun eq ⟨_,mem⟩
  let exp := prim.autToPow ℚ
  have lifted (f : ℂ ≃ₐ[ℚ] ℂ) : σ (exp f) ζ=f ζ := (power _).trans (prim.autToPow_spec ℚ f)
  have exp_eq (u : (ZMod N)ˣ) : exp (σ u)=u := by
    apply Units.ext
    apply ZMod.val_injective
    exact prim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      ((prim.autToPow_spec ℚ (σ u)).trans (power u))
  let φ : (ZMod N)ˣ →* ρ.range := {
    toFun u := ⟨ρ (σ u),σ u,rfl⟩
    map_one' := by
      apply Subtype.ext
      change ρ (σ 1)=1
      rw [←map_one ρ]; apply same
      simpa only [map_one] using lifted 1
    map_mul' a b := by
      apply Subtype.ext
      change ρ (σ (a*b))=ρ (σ a)*ρ (σ b)
      rw [←map_mul]; apply same
      simpa only [map_mul,exp_eq] using lifted (σ a*σ b) }
  refine ⟨φ,?_,?_,fun _ => rfl⟩
  · rintro ⟨_,f,rfl⟩
    exact ⟨exp f,Subtype.ext (same _ _ (lifted f))⟩
  · apply Subtype.ext
    change ρ (σ (-1))=1
    let conjugation := Complex.conjAe.restrictScalars ℚ
    have eq : σ (-1) ζ=conjugation ζ := by
      rw [power]
      change ζ^(-1 : ZMod N).val=conj ζ
      rw [←Complex.inv_eq_conj (norm_eq_one_of_pow_eq_one prim.pow_eq_one (NeZero.ne N))]
      apply eq_inv_of_mul_eq_one_left
      rw [←pow_succ]
      convert prim.pow_eq_one using 2
      cases N with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => rw [ZMod.val_neg_one]
    exact (same _ _ eq).trans ((detect conjugation 1 (Complex.conj_ofReal d)).trans (map_one ρ))

end CatLib
