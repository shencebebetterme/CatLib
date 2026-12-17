/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:18:14 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicFrameNorm
public import CatLib.Classification.RankFour.CubicTraceEvaluation

/-! # Traces of the reciprocals in a rational-plus-cubic formal-codegree orbit -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.Parameters
open IntermediateField Matrix
open scoped Classical

/-- Summing all complex embeddings of a finite normal field after
conjugating its argument gives the same trace. -/
theorem cubic_conjugate_trace (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ))
    (lift : ∀ i (x : K),τ i x=σ i x) (φ : ℂ ≃ₐ[ℚ] ℂ) (x : K) :
    (∑ i,τ i (φ x))=algebraMap ℚ ℂ (Algebra.trace ℚ K x) := by
  let f := φ.restrictNormal K
  have eq : (f x:ℂ)=φ x := AlgEquiv.restrictNormal_commutes φ K x
  rw [←eq]
  simp only [lift]
  rw [σ.sum_comp (fun ψ => ψ (f x)),←trace_eq_sum_embeddings,Algebra.trace_eq_of_algEquiv]

/-- For powers of a reciprocal codegree in the cubic orbit, the sum
over any three embeddings runs through that same complete orbit. -/
theorem CubicFrame.conjugate_reciprocal_powers {P : Parameters} {d : Fin 4→ℂ} (F : CubicFrame P d)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [IsGalois ℚ K] (gen : adjoin ℚ (Set.range d)=K)
    (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ)) (lift : ∀ i (x : K),τ i x=σ i x)
    (j : Fin 3) (n : ℕ) :
    (∑ i,((τ i ((F.τ j (∑ k,d k^2))⁻¹))^n))=∑ l,((F.τ l (∑ k,d k^2))⁻¹)^n := by
  subst K
  let K := adjoin ℚ (Set.range d)
  let H := ∑ k,d k^2
  have mem : H∈K := K.toSubalgebra.sum_mem fun k _ => K.toSubalgebra.pow_mem (subset_adjoin ℚ _ ⟨k,rfl⟩) 2
  let x : K := ⟨H⁻¹^n,K.toSubalgebra.pow_mem (K.inv_mem mem) n⟩
  have left := cubic_conjugate_trace K σ τ lift (F.τ j) x
  have right := cubic_conjugate_trace K F.σ F.τ F.lift_eq (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) x
  change (∑ i,τ i (F.τ j (H⁻¹^n)))=_ at left
  change (∑ i,F.τ i (H⁻¹^n))=_ at right
  simpa only [H,map_pow,map_inv₀] using left.trans right.symm

/-- The rational row has mass `p`; the three conjugate reciprocals have
total mass `1-p`. All four are positive real numbers. -/
theorem CubicFrame.reciprocal_vector {P : Parameters} {d : Fin 4→ℂ} (F : CubicFrame P d)
    (ch : P.IsCharacter d) :
    let v (i : Fin 4) := (cubicCodegrees F.r F.τ d i)⁻¹
    (∀ i,((v i).re:ℂ)=v i) ∧ (∀ i,0<(v i).re) ∧
    (∑ i : Fin 3,v i.succ)=1-v 0 := by
  intro v
  have allreal (k : Fin 4→ℂ) (char : P.IsCharacter k) : (∑ j,(k j).re^2:ℝ)= (∑ j,k j^2:ℂ) := by
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,char.real]
  have val (i : Fin 4) : ((∑ j,((cubicCharacterMatrix F.r F.τ d i j).re)^2:ℝ):ℂ)=cubicCodegrees F.r F.τ d i := by
    cases i using Fin.cases with
    | zero => simp [cubicCodegrees,cubicCharacterMatrix]
    | succ i =>
      change ((∑ j,(F.τ i (d j)).re^2:ℝ):ℂ)=F.τ i (∑ j,d j^2)
      rw [map_sum]
      simpa only [map_pow] using allreal (fun k => F.τ i (d k)) ⟨by simp [ch.1],fun a b => by
        simpa using congrArg (F.τ i) (ch.2 a b)⟩
  have pos (i : Fin 4) : 0<∑ j,((cubicCharacterMatrix F.r F.τ d i j).re)^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0,Finset.mem_univ _,by simp [F.unit]⟩
  have eq (i : Fin 4) : v i=((∑ j,((cubicCharacterMatrix F.r F.τ d i j).re)^2:ℝ)⁻¹:ℝ) := by
    change (cubicCodegrees F.r F.τ d i)⁻¹=_
    rw [←val,Complex.ofReal_inv]
  refine ⟨fun i => by rw [eq,Complex.ofReal_re],fun i => by rw [eq,Complex.ofReal_re];exact inv_pos.mpr (pos i),?_⟩
  have col := character_weighted_columns 0 (cubicCharacterMatrix F.r F.τ d) F.unit
    (cubicCodegrees F.r F.τ d) F.diag F.nz F.orthogonal 0
  simp only [F.unit,one_div,ite_true] at col
  rw [Fin.sum_univ_succ] at col
  linear_combination col

end CatLib.RankFour.Parameters
