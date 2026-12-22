/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:12:26 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeCUpper
public import CatLib.Models.WZW.Fields.Dimension

/-! # How automorphisms fixing the global dimension act on symplectic labels -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

variable {t : DynkinType} {k : ℕ} [Fintype (SimpleClass (W t k))]
local notation "B" => fusionBasedRingData (C := W t k) ℂ

theorem triple_mem (a b c : Weight t k) (h : t.verlinde k a b c ≠ 0) :
    (a.qdim : ℂ)*b.qdim*c.qdim ∈ (B).globalFPField := by
  let m := quantumModel t k
  have coeff : (B).coeff (m.labels a) (m.labels b) (m.labels c) ≠ 0 := by
    change (fusionClassBasis ℂ).repr (fusionClassBasis ℂ (m.labels a) *
      fusionClassBasis ℂ (m.labels b)) (m.labels c) ≠ 0
    rw [fusionClassBasis_mul_coeff,fusionMultiplicity_congr ℂ (m.repIso a) (m.repIso b) (m.repIso c)]
    intro hz
    apply h
    rw [quantumModel_verlinde_finrank]
    exact_mod_cast (Int.ofNat_eq_zero.mp hz)
  rw [← basis_fpDim a,← basis_fpDim b,← basis_fpDim c]
  exact (B).triple_mem_globalFPField (fusionBasedRingData_isFusion ℂ).2 coeff

end CatLib.WZW

namespace CatLib.WZW.TypeC
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "V" => exterior hn hk 1

def signAt (s : ℂ) (p : ZMod 2) : ℂ := if p = 0 then 1 else s

theorem signAt_add {s : ℂ} (hs : s*s=1) (p q : ZMod 2) :
    signAt s (p+q) = signAt s p * signAt s q := by
  fin_cases p <;> fin_cases q <;> simp [signAt,hs,show (1 : ZMod 2)+1=0 by decide]

variable [Fintype (SimpleClass (W (.C n hn) k))]
local notation "G" => fusionBasedRingData (C := W (T) k) ℂ

include hk in
theorem conjugate_dimensions (σ : ℂ ≃+* ℂ) (fix : ∀ x ∈ (G).globalFPField, σ x = x) :
    ∃ s : ℂ, s*s = 1 ∧ ∀ a : Weight (T) k,
      σ a.qdim = signAt s (parity n a.degree) * (a.qdim : ℂ) := by
  have sq (a : Weight (T) k) : σ a.qdim ^ 2 = (a.qdim : ℂ)^2 := by
    rw [← map_pow]
    exact fix _ ((global_le_iff _).mp le_rfl a)
  have aux (s : ℂ) (hs : s*s=1) (u : σ (V).qdim = s * (V).qdim) :
      ∀ a : Weight (T) k, σ a.qdim = signAt s (parity n a.degree) * (a.qdim : ℂ) := by
    refine column_induction (fun _ => rfl) ?_ ?_
    · rw [Weight.qdim_vacuum]
      simp [Weight.degree,Weight.vacuum,signAt,parity]
    intro a b j hj ha
    have he : b.degree = a.degree + step (true,j) := hj
    have p := vector_verlinde hn hk a b
    rw [ite_eq_left ⟨_,he⟩] at p
    have m := fix _ (triple_mem (V) a b (p ▸ one_ne_zero))
    have ne (x : Weight (T) k) : (x.qdim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr x.qdim_pos.ne'
    rw [map_mul,map_mul,u,ha] at m
    have g : parity n b.degree = parity n a.degree + 1 := by
      rw [he,map_add]
      exact congrArg _ (parity_eps hn hk j)
    rw [g,signAt_add hs,show signAt s 1 = s by simp [signAt]]
    apply mul_left_cancel₀ (mul_ne_zero (ne (V)) (ne a))
    apply mul_left_cancel₀ (map_ne_zero_iff σ σ.injective |>.mpr (ne b))
    linear_combination -(b.qdim : ℂ) * m + ((V).qdim : ℂ) * a.qdim * (sq b)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq (V)) with e|e
  · exact ⟨1,by simp,aux 1 (by simp) (by simpa using e)⟩
  · exact ⟨-1,by simp,aux (-1) (by simp) (by simpa using e)⟩

end CatLib.WZW.TypeC
