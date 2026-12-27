/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:29:27 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenModularity
import CatLib.Modular.MignardSchauenburg.Arithmetic
public import CatLib.ModularFunctor.HandleConjugate
public import CatLib.Models.SlTwo.TorusParameter

/-! # Loop eigenvalues on the odd-level adjoint handle block
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory FusionCenter Transitive
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {k : ℕ}
attribute [local instance] Transitive.numberedEven
local notation "J" => Fin (k / 2 + 1)

open ModularFunctor CatLib.SlTwo.Bracket

theorem fundamental_ratio (hk : 1 ≤ k) (j : Weight k) :
    (SlTwo.sMatrix k ⟨1,by omega⟩ j : ℂ) / (qdim k j : ℂ) =
      qPhase k (j.val+1) + (qPhase k (j.val+1))⁻¹ := by
  have hs : SlTwo.sMatrix k ⟨1,by omega⟩ j = qNumber k ((j.val+1)+(j.val+1)) := by
    rw [sMatrix_eq_div_sin,qNumber]
    push_cast
    congr 3
    ring
  have hn : (qdim k j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qdim_pos k j).ne'
  rw [hs,qNumber_phase_add,qNumber_succ,← add_mul,mul_div_cancel_right₀ _ hn]

/-- At odd level the largest even weight probes the even channels in
the same way as the fundamental weight of the ambient category. -/
theorem even_last_ratio (odd : k % 2 = 1) (j : J) :
    (evenRibbon k).sMatrix ℂ (evenLabels k j) (evenLabels k (Fin.last _)) /
      ribbonSimpleDimensionOver ℂ (evenRibbon k) (evenLabels k j) =
      qPhase k (2*j.val+1) + (qPhase k (2*j.val+1))⁻¹ := by
  have h : evenWeight k (Fin.last _) = (⟨1,by omega⟩ : Weight k).rev := by
    apply Fin.ext
    simp only [evenWeight,Function.Embedding.coeFn_mk,Fin.val_last,Fin.val_rev]
    omega
  have d := even_dim k j
  rw [even_sMatrix,SlTwo.sMatrix_symm,h,sMatrix_reflect,
    Even.neg_one_pow (show Even (evenWeight k j).val from ⟨j.val,two_mul _⟩),one_mul]
  change _ / ribbonSimpleDimension _ _ = _
  rw [d,fundamental_ratio (by omega)]
  rfl

/-- Choose a Galois transport from the reference quantum phase to the
negative square of an odd-order bracket root. -/
theorem exists_even_automorphism (odd : k % 2 = 1) {A : ℂˣ} (h : IsPrimitiveRoot A (k+2)) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (qPhase k 1) = -(A : ℂ)^2 := by
  have ho : Odd (k+2) := Nat.odd_iff.mpr (by omega)
  have hu := (IsPrimitiveRoot.coe_units_iff.mpr h).pow_of_coprime 2
    (Nat.coprime_two_left.mpr ho)
  have ht : IsPrimitiveRoot (-(A : ℂ)^2) (2*(k+2)) := by
    convert IsPrimitiveRoot.orderOf (-(A : ℂ)^2)
    rw [neg_eq_neg_one_mul,(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime]
    · simp [hu.eq_orderOf]
    · simp [← hu.eq_orderOf,Nat.odd_iff,odd]
  have hs : IsPrimitiveRoot (qPhase k 1) (2*(k+2)) := by
    rw [reference_qPhase,mul_one]
    exact (primitive_referenceRoot k).pow (by omega) (by omega)
  exact hs.exists_aut ht

theorem even_loopEigen (odd : k % 2 = 1) {A : ℂˣ} (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hs : σ (qPhase k 1) = -(A : ℂ)^2) (j : J) :
    σ ((evenRibbon k).sMatrix ℂ (evenLabels k j) (evenLabels k (Fin.last _)) /
      ribbonSimpleDimensionOver ℂ (evenRibbon k) (evenLabels k j)) =
        loopEigen A (evenWeight k j) := by
  have h : qPhase k (2*j.val+1) = qPhase k 1 ^ (2*j.val+1) := by rw [qPhase_pow,one_mul]
  rw [even_last_ratio odd,h,map_add,map_inv₀,map_pow,hs,(odd_two_mul_add_one j.val).neg_pow,
    ← pow_mul,inv_neg,loopEigen_eq]
  change -(A : ℂ)^(2*(2*j.val+1)) + -((A : ℂ)^(2*(2*j.val+1)))⁻¹ =
    -((A : ℂ)^(2*(2*j.val)+2) + ((A : ℂ)^(2*(2*j.val)+2))⁻¹)
  rw [mul_add _ _ 1,mul_one,neg_add]


/-- At an odd-order bracket parameter the probe distinguishes all
admissible even colours, including the two endpoints. -/
theorem even_loopEigen_inj {A : ℂˣ} {N m n : ℕ} (odd : Odd N) (h : IsPrimitiveRoot A N)
    (em : Even m) (en : Even n) (hm : m+3 ≤ N) (hn : n+3 ≤ N)
    (e : loopEigen A m = loopEigen A n) : m = n := by
  have hp := (IsPrimitiveRoot.coe_units_iff.mpr h).pow_of_coprime 2
    (Nat.coprime_two_left.mpr odd)
  let x := (A : ℂ)^2
  have hx : x ≠ 0 := hp.ne_zero (by omega)
  have he : x^(m+1)+(x^(m+1))⁻¹ = x^(n+1)+(x^(n+1))⁻¹ := by
    simpa only [loopEigen_eq,neg_inj,x,← pow_mul,mul_add,mul_one] using e
  rcases TensorCategory.MignardSchauenburg.pow_eq_or_eq_inv_of_add_inv_eq
    (pow_ne_zero _ hx) (pow_ne_zero _ hx) he with q|q
  · exact Nat.succ.inj (hp.pow_inj (by omega) (by omega) q)
  have d := hp.dvd_of_pow_eq_one (m+1+(n+1)) (by
    rw [pow_add]
    exact (congrArg (· * x^(n+1)) q).trans (inv_mul_cancel₀ (pow_ne_zero _ hx)))
  have ge := Nat.le_of_dvd (by omega) d
  have dv : N ∣ m+1+(n+1)-N := Nat.dvd_sub d (dvd_refl _)
  rw [Nat.even_iff] at em en
  rw [Nat.odd_iff] at odd
  exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) dv).elim

/-- After transport to the chosen odd-order parameter, the first
basis vector is the handlebody vacuum and the highest even probe has
the bracket eigenvalues on the remaining coevaluation vectors. -/
theorem exists_even_handle_basis (odd : k % 2 = 1) {A : ℂˣ} (h : IsPrimitiveRoot A (k+2)) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (qPhase k 1) = -(A : ℂ)^2 ∧
      letI := FusionCategory.conjugate (C := EvenPart k) σ.toRingEquiv
      HasHandleBasis ℂ (evenRibbon k) (evenLabels k (Fin.last _))
        (fun j : J => loopEigen A (evenWeight k j)) := by
  obtain ⟨σ,hs⟩ := exists_even_automorphism odd h
  exact ⟨σ,hs,conjugate_handle_basis ℂ (evenRibbon k) σ.toRingEquiv _
    (evenLabels k) (evenLabels_zero k) _ (even_loopEigen odd σ hs)⟩

end CatLib.SlTwo.SU2
