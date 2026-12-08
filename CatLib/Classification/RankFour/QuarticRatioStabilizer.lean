module

public import CatLib.Classification.RankFour.QuarticOrderMoments

/-! # The involution stabilizing a nonprimitive quartic ratio -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization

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

end CatLib.RankFour
