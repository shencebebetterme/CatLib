/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:59:25 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuarticTraceDomination
public import CatLib.Classification.RankFour.QuarticOrbitEstimate
public import CatLib.FusionCategory.Dimension.GlobalDNumber
public import CatLib.FusionCategory.Sphericalization.DimensionPairSearch
public import CatLib.NumberTheory.EmbeddingAction

/-! # Orientation and the ordinary dimension in the quartic branch of §9

The embedding maximizing the signed dimension may differ from the
embedding giving the Frobenius–Perron dimension. Translating the signed
spectrum alone preserves the quotient action because the quartic Galois
group is abelian.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CatLib SelfDualSphericalization IntermediateField
open scoped IntermediateField
set_option backward.isDefEq.respectTransparency false

private theorem conjugate_ratio_integral {z : ℂ} (h : IsDNumber z) (σ τ : ℂ ≃ₐ[ℚ] ℂ) :
    IsIntegral ℤ (σ z / τ z) := by
  have ratio := (isDNumber_iff_integral_ratios h.choose).mp h (τ.trans σ.symm)
  have eq := ratio.map σ.toRingEquiv.toRingHom.toIntAlgHom
  change IsIntegral ℤ (σ (z / σ.symm (τ z))) at eq
  simpa only [map_div₀,AlgEquiv.apply_symm_apply] using eq

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Ordered reciprocal spectra and the conjugate quotient used in both
quartic branches. The identity is the positive ordinary embedding and
the two smallest signed reciprocal weights occur in positions 0 and 1. -/
structure QuarticReciprocalOrbit (D : ℝ) (E : ℂ) (K : IntermediateField ℚ ℂ)
    (u v : ℝ) where
  τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ)
  γ : ℂ ≃ₐ[ℚ] ℂ
  ρ : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm (Fin 4)
  p : Fin 4 → ℝ
  q : Fin 4 → ℝ
  α : Fin 4 → ℝ
  h : ℕ
  idτ : ∀ x,τ 0 x=x
  dist : Function.Injective (fun i => τ i (D:ℂ))
  move : ∀ σ i (z : K),τ (ρ σ i) z=σ (τ i z)
  transitive : ∀ i j, ∃ σ, ρ σ i=j
  comm : ∀ σ γ, Commute (ρ σ) (ρ γ)
  signed_mem : γ E∈K
  perron : ∀ i,τ i (D:ℂ)=(p i:ℂ)⁻¹
  signed : ∀ i,τ i (γ E)=(q i:ℂ)⁻¹
  identity : p 0=1/D
  pp : ∀ i, 0<p i
  qp : ∀ i, 0<q i
  strict : p 0<q 0
  least : ∀ i, q 0≤q i
  second : ∀ i : Fin 3,q 1≤q i.succ
  sump : ∑ i,p i=1
  sumq : ∑ i,q i=1
  ratio : ∀ i,p i=α i*q i
  integral : ∀ i,IsIntegral ℤ (α i:ℂ)
  conjugates : ∀ σ i,σ (α i:ℂ)=(α (ρ σ i):ℂ)
  quotient : ∀ i j,IsIntegral ℤ ((α i:ℂ)/(α j:ℂ))
  hp : 0<h
  norm : ∏ i,α i=(h:ℝ)^2
  trace : ∑ i,1/q i ≤ ∑ i,1/p i
  ordinaryMoment : ∑ i,(p i)^2=u
  signedMoment : ∑ i,(q i)^2=v
  outside : (Real.sqrt 2:ℂ) ∉ K → u+v≤4/5

/-- The paired orbit is obtained from central induction and the abelian
quartic action, including when some signed codegrees repeat. -/
theorem quartic_reciprocal_orbit_of_strict (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯=4)
    (strict : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, (σ (signedSquaredDimension sd)).re < fusionGlobalFPDim (C := C) ℂ) :
    Nonempty (QuarticReciprocalOrbit (fusionGlobalFPDim (C := C) ℂ) (signedSquaredDimension sd)
      (signedDimensionField sd) (reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re
      (reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re) := by
  classical
  let D := fusionGlobalFPDim (C := C) ℂ
  let E := signedSquaredDimension sd
  let K := signedDimensionField sd
  have rank : Fintype.card (SimpleClass C)=4 := (Fintype.card_congr e).symm.trans (Fintype.card_fin 4)
  have field : K=ℚ⟮(D:ℂ)⟯ := signedDimensionField_eq_perron sd (degree.trans rank.symm)
  have kd : Module.finrank ℚ K=4 := field ▸ degree
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  obtain ⟨gal,_,abel⟩ := signed_quartic_field_abelian sd rank degree
  let : IsGalois ℚ K := gal
  let : IsMulCommutative (K ≃ₐ[ℚ] K) := abel
  have dmem : (D:ℂ) ∈ K := field ▸ mem_adjoin_simple_self ℚ (D:ℂ)
  have emem : E ∈ K := K.sum_mem (fun i _ => K.pow_mem (subset_adjoin ℚ _ ⟨i,rfl⟩) 2)
  obtain ⟨τ,p,q,h,idτ,dist,fo,go,id₀,pq,pos,sp,sq,hpos,prod,budget⟩ :=
    quartic_reciprocal_spectra_of_strict sd e hu degree strict
  obtain ⟨ρ,move,transitive,comm⟩ := embedding_permutation_action K kd ⟨D,dmem⟩ τ dist
  obtain ⟨j,_,least⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  obtain ⟨γ,hγ⟩ := transitive 0 j
  let π := ρ γ
  let Q (i : Fin 4) := q (π i)
  let α (i : Fin 4) := p i/Q i
  have qpos (i) : 0<Q i := (pos _).2.1
  have identity (i) : (α i:ℂ)=τ (π i) E / τ i (D:ℂ) := by
    rw [show (α i:ℂ)=(p i:ℂ)/(q (π i):ℂ) by simp [α,Q],(pq _).1,(pq _).2,inv_div_inv]
  have int (i) : IsIntegral ℤ (α i:ℂ) := by
    have h₁ := (conjugate_perron_quotient sd ((τ (π i)).trans (τ i).symm)).map
      (τ i).toRingEquiv.toRingHom.toIntAlgHom
    change IsIntegral ℤ (τ i ((τ i).symm (τ (π i) E) / (D:ℂ))) at h₁
    simpa only [identity,map_div₀,AlgEquiv.apply_symm_apply] using h₁
  have movable (σ i) : σ (α i:ℂ)=(α (ρ σ i):ℂ) := by
    have commute : π (ρ σ i) = ρ σ (π i) := Equiv.congr_fun (comm γ σ).eq i
    rw [identity,identity,map_div₀,commute,move σ (π i) ⟨E,emem⟩,move σ i ⟨D,dmem⟩]
  have quot (i j) : IsIntegral ℤ ((α i:ℂ)/(α j:ℂ)) := by
    have h₁ := conjugate_ratio_integral (signedSquaredDimension_isDNumber sd) (τ (π i)) (τ (π j))
    have h₂ := conjugate_ratio_integral (IntrinsicSphericalization.globalFPDim_isDNumber (C := C)) (τ j) (τ i)
    rw [identity,identity,div_div_div_comm]
    simpa only [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_comm,mul_left_comm,mul_assoc] using h₁.mul h₂
  have normalized : ∏ i, α i=(h:ℝ)^2 := by
    rw [show (∏ i,α i)=(∏ i,p i)/(∏ i,Q i) from Finset.prod_div_distrib p Q,Equiv.prod_comp π q,prod]
    exact mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr fun i _ => (pos i).2.1.ne')
  have perron (i) : ((1/p i:ℝ):ℂ)=τ i (D:ℂ) := by simp only [one_div,Complex.ofReal_inv,(pq i).1,inv_inv,D]
  have signed (i) : ((1/q i:ℝ):ℂ)=τ i E := by simp only [one_div,Complex.ofReal_inv,(pq i).2,inv_inv,E]
  have trace := signed_trace_le_ordinary sd e _ _ fo go
  change (∑ i,τ i E).re ≤ (∑ i,τ i (D:ℂ)).re at trace
  simp only [← signed,← perron,← Complex.ofReal_sum,Complex.ofReal_re] at trace
  have starts (i) : ρ (τ i) 0=i := dist (by simpa only [idτ] using move (τ i) 0 ⟨D,dmem⟩)
  have signed' (i) : τ i (γ E)=τ (π i) E := by
    have initial := move γ 0 ⟨E,emem⟩
    change τ (π 0) E=γ (τ 0 E) at initial
    rw [idτ] at initial
    rw [←initial,← move (τ i) (π 0) ⟨E,emem⟩]
    exact congrArg (fun k => τ k E) ((Equiv.congr_fun (comm (τ i) γ).eq 0).trans
      (congrArg π (starts i)))
  have gm : γ E∈K := (AlgEquiv.restrictNormal_commutes γ K ⟨E,emem⟩) ▸ ((AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℂ) K γ) ⟨E,emem⟩).property
  have moment (f : Fin 4 → ℂ) (p : Fin 4 → ℝ) (hp : ∀ i, 0<p i) (eq : ∀ i,(p i:ℂ)=(f i)⁻¹)
      (T : SignedTensor) (r : tensorCasimirPolynomial T=∏ i,(Polynomial.X-Polynomial.C (f i))) :
      (∑ i,(p i)^2)=(reciprocalSquareMoment (tensorCasimirPolynomial T)).re := by
    have nz (i) : f i≠0 := by
      intro z; have bad := eq i; rw [z,inv_zero] at bad
      exact (hp i).ne' (by exact_mod_cast bad)
    rw [r,reciprocalSquareMoment_roots _ nz]
    simp only [←eq,←Complex.ofReal_pow,←Complex.ofReal_sum,Complex.ofReal_re]
  have op := moment _ p (fun i => (pos i).1) (fun i => (pq i).1) _ fo
  have sm := moment _ q (fun i => (pos i).2.1) (fun i => (pq i).2) _ go
  obtain ⟨v,_,less⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3)) (fun i => Q i.succ) Finset.univ_nonempty
  let s := Equiv.swap (1:Fin 4) v.succ
  have zero : s 0=0 := Equiv.swap_apply_of_ne_of_ne (by decide) v.succ_ne_zero.symm
  have one : s 1=v.succ := Equiv.swap_apply_left .. 
  let R := s.symm.permCongrHom.toMonoidHom.comp ρ
  have applyR (σ i) : s (R σ i)=ρ σ (s i) := s.apply_symm_apply _
  refine ⟨⟨fun i => τ (s i),γ,R,fun i => p (s i),fun i => Q (s i),fun i => α (s i),h,
    zero ▸ idτ,dist.comp s.injective,?_,?_,?_,gm,?_,?_,zero ▸ id₀,
    fun _ => (pos _).1,fun _ => qpos _,?_,?_,?_,(Equiv.sum_comp s p).trans sp,
    (Equiv.sum_comp s Q).trans ((Equiv.sum_comp π q).trans sq),fun i => (div_mul_cancel₀ _ (qpos _).ne').symm,
    fun i => int _,?_,fun i j => quot _ _,hpos,(Equiv.prod_comp s α).trans normalized,?_,?_,?_,?_⟩⟩
  · intro σ i y; rw [applyR,move σ (s i) y]
  · intro i j
    obtain ⟨σ,hσ⟩ := transitive (s i) (s j)
    exact ⟨σ,s.injective ((applyR σ i).trans hσ)⟩
  · intro σ δ; exact (comm σ δ).map s.symm.permCongrHom.toMonoidHom
  · intro i; simpa only [one_div,Complex.ofReal_inv] using (perron (s i)).symm
  · intro i; rw [signed',← signed]; simp [Q,one_div]
  · rw [zero]; exact (pos _).2.2
  · intro i; change q (ρ γ (s 0))≤q (π (s i)); rw [zero,hγ]; exact least _ (Finset.mem_univ _)
  · intro i
    obtain ⟨l,z⟩ := Fin.exists_succ_eq_of_ne_zero (show s i.succ≠0 from
      fun h => i.succ_ne_zero (s.injective (h.trans zero.symm)))
    rw [one,←z]; exact less _ (Finset.mem_univ _)
  · intro σ i; rw [applyR,movable]
  · rw [Equiv.sum_comp s (fun i => 1/Q i),Equiv.sum_comp s (fun i => 1/p i)]
    exact (Equiv.sum_comp π (fun i => 1/q i)).trans_le trace
  · exact (Equiv.sum_comp s (fun i => (p i)^2)).trans op
  · exact (Equiv.sum_comp s (fun i => (Q i)^2)).trans ((Equiv.sum_comp π (fun i => (q i)^2)).trans sm)
  · rw [←op,←sm]; exact budget.2

/-- Nonspherical categories satisfy the strict Perron inequality at every embedding. -/
theorem exists_quartic_reciprocal_orbit (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯=4)
    (ns : ¬AdmitsSphericalStructure C) :
    Nonempty (QuarticReciprocalOrbit (fusionGlobalFPDim (C := C) ℂ) (signedSquaredDimension sd)
      (signedDimensionField sd) (reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re
      (reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re) :=
  quartic_reciprocal_orbit_of_strict sd e hu degree (fun σ => (conjugate_signed_dimension_bounds sd σ ns).2.2)

/-- Outside fields containing √2, Lemma 9.4 bounds the dimension of an
actual nonspherical categorification. The finite arithmetic check is
separate from the categorical argument. -/
theorem quartic_dimension_lt_of_check (checked : QuarticBounds.Outside.CheckedThrough 41)
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯=4)
    (ns : ¬AdmitsSphericalStructure C) (out : (Real.sqrt 2:ℂ) ∉ signedDimensionField sd) :
    fusionGlobalFPDim (C := C) ℂ < 950 := by
  obtain ⟨A⟩ := exists_quartic_reciprocal_orbit sd e hu degree ns
  have low := QuarticBounds.Outside.cutoff_of_oriented_orbit checked A.ρ A.transitive A.comm A.p A.q A.α
    A.pp A.qp A.sump A.sumq A.ratio A.strict A.least A.integral A.conjugates A.quotient A.h A.hp A.norm A.trace
    (by rw [A.ordinaryMoment,A.signedMoment]; exact A.outside out)
  rw [A.identity] at low
  linarith only [(lt_div_iff₀ (fusionGlobalFPDim_pos (C := C))).mp low]

end CatLib.RankFour
