/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:40:43 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticOrderMoments
public import CatLib.Classification.RankFour.FreeInvolutionNorm

/-! # The involution stabilizing a nonprimitive quartic ratio -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization Polynomial

variable {D : ℝ} {E : ℂ} {K : IntermediateField ℚ ℂ} {u v : ℝ}

/-- In a regular abelian action on four embeddings, a repeated but
nonconstant ratio is fixed by an involution interchanging the first
embedding with another one. -/
theorem QuarticReciprocalOrbit.stabilizing_involution (A : QuarticReciprocalOrbit D E K u v)
    (repeated : ¬Function.Injective A.α) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, let π := A.ρ σ
      π 0≠0 ∧ π (π 0)=0 ∧ ∀ j,A.α (π j)=A.α j := by
  have varies : ¬∀ i,A.α i=A.α 0 := by
    intro equal
    have mass := A.sump
    simp_rw [A.ratio,equal] at mass
    rw [←Finset.mul_sum,A.sumq,mul_one] at mass
    have bad := A.strict
    rw [A.ratio,mass,one_mul] at bad
    exact (lt_irrefl _ bad)
  have multiple : ∃ l m,A.α l=A.α m ∧ l≠m := by
    by_contra! same
    exact repeated (fun _ _ h => same _ _ h)
  obtain ⟨l,m,eq,ne⟩ := multiple
  obtain ⟨τ,moves⟩ := A.transitive l 0
  let i := A.ρ τ m
  have nz : i≠0 := fun zero => ne ((A.ρ τ).injective (moves.trans zero.symm))
  have equal : A.α i=A.α 0 := by
    apply Complex.ofReal_injective
    rw [←moves,←A.conjugates τ l,←A.conjugates τ m,eq]
  obtain ⟨σ,move⟩ := A.transitive 0 i
  let π := A.ρ σ
  have fixed (j) : A.α (π j)=A.α j := by
    obtain ⟨t,ht⟩ := A.transitive 0 j
    have c : π (A.ρ t 0)=A.ρ t i := (Equiv.congr_fun (A.comm σ t).eq 0).trans (congrArg (A.ρ t) move)
    apply Complex.ofReal_injective
    rw [←ht,c,←A.conjugates t i,←A.conjugates t 0,equal]
  have free (j) : π j≠j := by
    obtain ⟨t,ht⟩ := A.transitive 0 j
    have c : π (A.ρ t 0)=A.ρ t i := (Equiv.congr_fun (A.comm σ t).eq 0).trans (congrArg (A.ρ t) move)
    rw [←ht,c]
    exact (A.ρ t).injective.ne nz
  refine ⟨σ,free 0,?_,fixed⟩
  by_contra h
  have cycles : ∀ p : Equiv.Perm (Fin 4), (∀ j,p j≠j) → p (p 0)≠0 →
      ∀ j, j=0 ∨ j=p 0 ∨ j=p (p 0) ∨ j=p (p (p 0)) := by decide +kernel
  apply varies
  intro j
  rcases cycles π free h j with rfl|rfl|rfl|rfl <;> simp only [fixed]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) {v w : ℝ}

local notation "E₀" => signedSquaredDimension sd
local notation "D₀" => fusionGlobalFPDim (C:=C) ℂ

/-- A nonprimitive ratio gives equality in (3.4) at a nontrivial
conjugate, and the Galois conjugate of the Perron quotient is its inverse. -/
theorem QuarticReciprocalOrbit.stabilizing_conjugate
    (A : QuarticReciprocalOrbit D₀ E₀ (signedDimensionField sd) v w) (repeated : ¬Function.Injective A.α) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (D₀:ℂ)≠(D₀:ℂ) ∧ σ (σ (D₀:ℂ))=(D₀:ℂ) ∧
      σ ((D₀:ℂ)/σ D₀)=((D₀:ℂ)/σ D₀)⁻¹ ∧ A.γ E₀/σ (A.γ E₀)=(D₀:ℂ)/σ D₀ := by
  obtain ⟨σ,nz,two,fix⟩ := A.stabilizing_involution repeated
  have value (j) := A.move σ j ⟨(D₀:ℂ),perron_mem_signedDimensionField sd⟩
  have mix : A.τ (A.ρ σ 0) (D₀:ℂ)=σ (D₀:ℂ) := by simpa only [A.idτ] using value 0
  have back : σ (σ (D₀:ℂ))=(D₀:ℂ) := by rw [←mix,←value,two,A.idτ]
  have start : A.γ E₀/(D₀:ℂ)=(A.α 0:ℂ) := by simpa only [A.idτ] using A.embedding_ratio sd 0
  have same : σ (A.γ E₀/(D₀:ℂ))=A.γ E₀/(D₀:ℂ) := by rw [start,A.conjugates,fix]
  have d : (D₀:ℂ)≠0 := by exact_mod_cast (fusionGlobalFPDim_pos (C:=C)).ne'
  have e0 : A.γ E₀≠0 := by
    intro z
    have eq := A.signed 0
    simp [z] at eq
    exact (A.qp 0).ne (by exact_mod_cast eq)
  rw [map_div₀] at same
  refine ⟨σ,fun h => nz (A.dist (mix.trans (h.trans (A.idτ _).symm))),back,?_,?_⟩
  · rw [map_div₀,back,inv_div]
  · apply (div_eq_div_iff (by simpa only [ne_eq,map_eq_zero] using e0) ((map_ne_zero σ).mpr d)).mpr
    linear_combination -((div_eq_div_iff ((map_ne_zero σ).mpr d) d).mp same)

include sd in
/-- A quotient of two Perron conjugates is totally positive. -/
theorem perron_quotient_totally_positive (τ σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ r : ℝ, 0<r ∧ σ ((D₀:ℂ)/τ D₀)=(r:ℂ) := by
  have a := globalFPDim_conjugate_positive sd σ.toRingEquiv
  have b := globalFPDim_conjugate_positive sd (τ.trans σ).toRingEquiv
  change 0<(σ (D₀:ℂ)).re ∧ (σ (D₀:ℂ)).im=0 at a
  change 0<(σ (τ (D₀:ℂ))).re ∧ (σ (τ (D₀:ℂ))).im=0 at b
  refine ⟨_,div_pos a.1 b.1,?_⟩
  rw [map_div₀,Complex.ofReal_div,Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr a.2),
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr b.2)]

include sd in
/-- A nonzero nonnegative Fibonacci multiplicity in a Perron quotient
must equal one. At the other embedding its value is 1+n(1−φ)>0. -/
theorem fibonacci_quotient_coefficient (τ : ℂ ≃ₐ[ℚ] ℂ) {φ : ℝ}
    (positive : 0<φ) (fib : φ^2=1+φ) (n : ℕ) (nonzero : n≠0)
    (eq : (D₀:ℂ)/τ D₀=1+(n:ℂ)*(φ:ℂ)) : n=1 := by
  have int : IsIntegral ℤ (φ:ℂ) := by
    refine ⟨Polynomial.X^2-(Polynomial.X+1),Polynomial.monic_X_pow_sub (by compute_degree; norm_num),?_⟩
    change Polynomial.aeval (φ:ℂ) ((Polynomial.X:ℤ[X])^2-(Polynomial.X+1))=0
    simp only [map_sub,map_add,map_pow,Polynomial.aeval_X,map_one,←Complex.ofReal_pow]
    exact_mod_cast (show φ^2-(φ+1)=0 by linarith)
  obtain ⟨σ,move⟩ := FreeInvolution.root_conjugate (t:=1) (by decide) (by simpa using fib) int
  obtain ⟨r,rp,rv⟩ := perron_quotient_totally_positive sd τ σ
  rw [eq,map_add,map_one,map_mul,map_natCast,move] at rv
  have val : 1+(n:ℝ)*(1-φ)=r := by exact_mod_cast rv
  have large : 3/2<φ := by
    by_contra! small
    nlinarith only [fib,mul_nonneg (sub_nonneg.mpr small) (show 0≤φ+1/2 by linarith)]
  by_contra wrong
  have two : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  nlinarith only [val,rp,large,mul_le_mul_of_nonpos_right two (show 1-φ≤0 by linarith)]

end CatLib.RankFour
