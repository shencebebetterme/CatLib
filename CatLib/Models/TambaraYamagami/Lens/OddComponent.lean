/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:38:57 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.Spectrum
public import CatLib.Algebra.Bicharacter.Primary
public import CatLib.Algebra.Bicharacter.OddFibers

/-! # Extracting odd components from the odd moments of the Gauss spectrum -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Lens
open Bicharacter
open scoped Classical ComplexConjugate
attribute [local instance] Bicharacter.refinementCount
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ) (τ σ : ℂ)
    [IsParameterPair χ τ] [IsParameterPair ψ σ]
local notation "N" => (Fintype.card A : ℂ)

variable {m d : ℕ} (odd : Odd m) (cop : m.Coprime d) (size : Fintype.card A = m*d)

include odd cop size in
private theorem split_spectrum (q : Refinements χ)
    (diag : ∀ x : killed A m, q.val x ^ 2 = χ x x) (j : ℕ) :
    spectrum χ τ (m+2*d*j) =
      (∑ a, scaled (Bicharacter.restrict χ (killed A m)) (square χ τ q ^ (2*d)) d a ^ j) *
      (∑ b : killed A d, (square χ τ q / (q.val b : ℂ)) ^ m) := by
  rw [spectrum_eq χ τ q,← (torsionSplit A cop size).toEquiv.sum_comp,Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (square χ τ q / (q.val (a.val + b.val) : ℂ)) ^ _ = _
  have e : (q.val a : ℂ)^m = 1 := by
    rw [← Units.val_pow_eq_pow_val,q.property.pow_odd odd a.property,Units.val_one]
  have f : (q.val b : ℂ)^(2*d) = 1 := by
    rw [← Units.val_pow_eq_pow_val,q.property.pow_twice b.property,Units.val_one]
  have z : (q.val a : ℂ)^2 = (χ a a : ℂ) := by
    rw [← Units.val_pow_eq_pow_val,diag]
  rw [q.property a.val b.val,orthogonal χ cop a b,one_mul,Units.val_mul,pow_add,pow_mul,
    div_pow,div_pow,mul_pow,mul_pow,e,f,one_mul,mul_one,pow_mul (q.val a : ℂ),z]
  rw [scaled,Bicharacter.restrict,div_eq_mul_inv _ ((χ a a : ℂ) ^ d),mul_comm,div_pow]

include odd cop size in
theorem extract (q : Refinements χ)
    (diag : ∀ x : killed A m, q.val x ^ 2 = χ x x) (j : ℕ) :
    spectrum χ τ m *
      (∑ a, scaled (Bicharacter.restrict χ (killed A m)) (square χ τ q ^ (2*d)) d a ^ j) =
      (torsion A m : ℂ) * spectrum χ τ (m+2*d*j) := by
  have u := split_spectrum χ τ odd cop size q diag 0
  simp only [mul_zero,add_zero,pow_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at u
  rw [split_spectrum χ τ odd cop size q diag j,u,torsion]
  ring

include odd cop size in
theorem component (size' : Fintype.card B = m*d) (t : torsion A m = torsion B m)
    (s : ∀ j, Odd j → spectrum χ τ j = spectrum ψ σ j) :
    Isometric (Bicharacter.restrict χ (killed A m)) (Bicharacter.restrict ψ (killed B m)) := by
  have := component_nondegenerate χ cop size
  have := component_nondegenerate ψ cop size'
  have : NeZero m := ⟨by obtain ⟨k,rfl⟩ := odd; omega⟩
  obtain ⟨q,hq,eq⟩ := adapted_refinement χ odd
  obtain ⟨r,hr,er⟩ := adapted_refinement ψ odd
  let u : Refinements χ := ⟨q,hq⟩
  let v : Refinements ψ := ⟨r,hr⟩
  have ne : square χ τ u ≠ 0 := fun e => by simpa [e] using square_unit χ τ u
  refine scaled_classification _ _ (odd_torsion A odd) (odd_torsion B odd) cop
    (fun a => Subtype.ext a.property) (fun b => Subtype.ext b.property) (pow_ne_zero (2*d) ne)
    (v := square ψ σ v ^ (2*d)) fun j => ?_
  apply mul_left_cancel₀ (spectrum_ne_zero χ τ odd)
  have hj : Odd (m+2*d*j) := odd.add_even (by rw [mul_assoc]; exact even_two_mul _)
  rw [extract χ τ odd cop size u eq j,s _ odd,extract ψ σ odd cop size' v er j,t,s _ hj]

end CatLib.TambaraYamagami.Lens
