/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:02:06 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicAlignedLifts
public import CatLib.Classification.RankFour.CubicActualNorm
public import CatLib.Classification.RankFour.CubicArithmeticData
public import CatLib.Classification.RankFour.CubicInducedUnit
public import CatLib.Classification.RankFour.CubicTraceEvaluation
public import CatLib.Classification.RankFour.QuarticSignedOrder
public import CatLib.FusionCategory.Sphericalization.GaloisComparison

/-! # Cubic trace pairing in §3.2 of Dong–Palcoux–Plessis, v2

The rational character contributes a correction to the cubic field trace.
This correction vanishes on the difference between a Galois column and the
identity, even after multiplication by a virtual object.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionCenter SelfDualSphericalization CharacterProjector
open scoped Classical CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid fusionCategory_center
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)

local instance : Fintype (SimpleClass (Cover sd)) := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)

/-- On the kernel of the rational row the cubic trace is the signed unit
coefficient, hence is integral even on virtual objects. -/
theorem cubic_trace_integer_on_kernel
    (F : Parameters.CubicFrame (Parameters.read (signedTensor sd e))
      (fun i => positiveLiftDimension sd (e i)))
    (χ : GrothendieckRing (Cover sd) →+* ℂ)
    (row : ∀ b i, χ (GrothendieckRing.of (simpleClasses sd (b,e i)).rep) =
      (if b then -1 else 1)*(F.r i:ℂ))
    (x : GrothendieckRing (Cover sd)) (hx : χ x = 0) :
    ∃ n : ℤ, ∑ i, F.τ i (pivotalCharacter (coverPivotal sd) x / signedSquaredDimension sd) = n := by
  let B := simpleBasis (C := Cover sd) ℂ
  let p := pivotalCharacter (coverPivotal sd)
  let E := signedSquaredDimension sd
  let g := ∑ j,(F.r j:ℂ)^2
  have mass : ∑ j,positiveLiftDimension sd (e j)^2=E := e.sum_comp (fun j => positiveLiftDimension sd j ^ 2)
  have mark (j : SimpleClass (Cover sd)) :
      ∃ n : ℤ, ∑ i,F.τ i (p (B j)/E)=(n:ℂ) - χ (B j)/g := by
    obtain ⟨⟨b,j⟩,rfl⟩ := (simpleClasses sd).surjective j
    obtain ⟨k,rfl⟩ := e.surjective j
    have col := F.embedding_sum k
    rw [mass] at col
    simp only [B,p,simpleBasis_apply,pivotalCharacter_of,dimension_signed_simple,row]
    cases b
    · refine ⟨if k=0 then 1 else 0,?_⟩
      simpa [g] using col
    · refine ⟨-(if k=0 then 1 else 0 : ℤ),?_⟩
      simpa [g,neg_div,sub_eq_add_neg,add_comm] using congrArg Neg.neg col
  choose n hn using mark
  refine ⟨∑ j,B.repr x j*n j,?_⟩
  have correction : (∑ j, (B.repr x j : ℂ)*χ (B j)) = 0 := by
    simpa only [← zsmul_eq_mul,←map_zsmul,←map_sum,B.sum_repr] using hx
  change (∑ i,F.τ i (p x/E))=_
  conv_lhs => rw [← B.sum_repr x,map_sum,Finset.sum_div]
  simp only [map_sum,zsmul_eq_mul,mul_div_assoc,map_mul,map_intCast]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hn,mul_sub,Finset.sum_sub_distrib,←mul_div_assoc,←Finset.sum_div,
    correction,zero_div,sub_zero,Int.cast_sum,Int.cast_mul]

/-- The two traces in §3.2 are congruent modulo integers for every pair of
Galois translates. The trace here is the sum over the signed cubic frame. -/
theorem cubic_galois_pairing_congruence (hu : e 0=fusionUnitClass ℂ)
    (F : Parameters.CubicFrame (Parameters.read (signedTensor sd e))
      (fun i => positiveLiftDimension sd (e i)))
    (σ τ : ℂ ≃ₐ[ℚ] ℂ) :
    let E := signedSquaredDimension sd
    let D := (fusionGlobalFPDim (C := C) ℂ:ℂ)
    ∃ n : ℤ, ∑ i,F.τ i ((E / σ E - 1) / τ D) = n := by
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  let E := signedSquaredDimension sd
  let D := (fusionGlobalFPDim (C := C) ℂ:ℂ)
  let P := Parameters.read (signedTensor sd e)
  have rational : P.IsCharacter (fun j => (F.r j:ℂ)) := by
    refine ⟨?_,fun a b => ?_⟩
    · change (F.r 0:ℂ)=1
      exact_mod_cast F.rational.1
    · change (F.r a:ℂ)*F.r b=∑ k, ((Parameters.read (signedTensor sd e)).tensor a b k:ℂ)*F.r k
      exact_mod_cast F.rational.2 a b
  obtain ⟨χ,row,code⟩ := cubic_cover_row sd e hu true P (read_signedTensor sd e hu)
    (fun j => (F.r j:ℂ)) rational
  obtain ⟨B,_,eval⟩ := InducedUnit.exists_galois_column (coverPivotal sd)
    (coverPivotal_spherical sd) (fun i => cover_selfDual sd i.rep) σ.toRingEquiv
  let b := GrothendieckRing.of B.1.rep.1
  let p := pivotalCharacter (coverPivotal sd)
  have rone : χ b=1 := by
    have hz := F.nz 0
    change (∑ j,(F.r j:ℂ)^2)≠0 at hz
    simpa [b,code,hz,map_ofNat] using eval χ
  have ne : E≠0 := by
    have h := sphericalGlobalDimension_ne_zero (coverPivotal sd) (coverPivotal_spherical sd)
    rw [cover_dimension_eq_twice] at h
    exact right_ne_zero_of_mul h
  have dim : codegree p = 2*E := by
    simpa only [p,codegree,pivotalCharacter_of] using cover_dimension_eq_twice sd
  have pb : p b=E/σ E := by
    simpa [b,dim,map_ofNat,mul_div_mul_left] using eval p
  obtain ⟨c,hc⟩ := perron_quotient_mem sd τ
  change p c = E/τ D at hc
  have kernel : χ ((b-1)*c)=0 := by simp [rone]
  obtain ⟨n,h⟩ := cubic_trace_integer_on_kernel sd e F χ (by simpa using row) _ kernel
  refine ⟨n,?_⟩
  change (∑ i,F.τ i (p ((b-1)*c)/E))=_ at h
  simp only [map_mul,map_sub,map_one,pb,hc] at h
  change (∑ i,F.τ i ((E / σ E - 1) / τ D)) = n
  rwa [show (E / σ E - 1) * (E / τ D) / E = (E / σ E - 1) / τ D by field_simp [ne]] at h

/-- Both nonidentity cyclic translates cannot increase the trace pairing
of triples whose strict minima occur at the same embedding. -/
theorem cubic_cyclic_pairing_decreases (q a : Fin 3 → ℝ)
    (hq : ∀ i, i≠0 → q 0 < q i) (ha : ∀ i, i≠0 → a 0 < a i) :
    ∃ k : Fin 3, ∑ i,q i * a (i+k) < ∑ i,q i * a i := by
  by_cases h : q 1 ≤ q 2
  · refine ⟨1,?_⟩
    simp only [Fin.sum_univ_three]
    change q 0*a 1+q 1*a 2+q 2*a 0<_
    nlinarith only [mul_pos (sub_pos.mpr (ha 1 (by decide))) (sub_pos.mpr (hq 1 (by decide))),
      mul_nonneg (sub_nonneg.mpr (ha 2 (by decide)).le) (sub_nonneg.mpr h)]
  · refine ⟨2,?_⟩
    simp only [Fin.sum_univ_three]
    change q 0*a 2+q 1*a 0+q 2*a 1<_
    nlinarith only [mul_pos (sub_pos.mpr (ha 2 (by decide))) (sub_pos.mpr (hq 2 (by decide))),
      mul_nonneg (sub_nonneg.mpr (ha 1 (by decide)).le) (sub_nonneg.mpr (le_of_not_ge h))]

open IntermediateField
open scoped IntermediateField

private def embeddingShift (K : IntermediateField ℚ ℂ) [IsGalois ℚ K]
    (g : ℂ ≃ₐ[ℚ] ℂ) : Equiv.Perm (K →ₐ[ℚ] ℂ) where
  toFun ψ := ψ.comp (g.restrictNormal K).toAlgHom
  invFun ψ := ψ.comp (g.restrictNormal K).symm.toAlgHom
  left_inv ψ := by ext; simp
  right_inv ψ := by ext; simp

/-- In a normal cubic field each embedding acts on a numbered orbit as
the cyclic translation specified by its value at the identity. -/
private theorem cubic_lifts_translate (K : IntermediateField ℚ ℂ) [IsGalois ℚ K]
    (φ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)) (lift : ∀ i (x : K), τ i x=φ i x)
    (zero : ∀ x : K, τ 0 x=x) (k i : Fin 3) (x : K) : τ i (τ k x)=τ (i+k) x := by
  let π := (φ.trans (embeddingShift K (τ k))).trans φ.symm
  have res (z : K) : ((τ k).restrictNormal K z:ℂ)=τ k z := (τ k).restrictNormal_commutes K z
  have val (j) (z : K) : τ j (τ k z)=τ (π j) z := by
    rw [←res z,lift,lift]
    simp [π,embeddingShift]
  have at0 : π 0=k := by
    apply φ.injective
    ext z
    rw [←lift,←lift,←val,←res z,zero]
  have free (j) (eq : π j=j) : k=0 := by
    apply φ.injective
    ext z
    rw [←lift,←lift,zero]
    exact (τ j).injective (by rw [val,eq])
  by_cases hk : k=0
  · rw [hk,zero,add_zero]
  have enumerate : ∀ (p : Equiv.Perm (Fin 3)) (k : Fin 3), p 0=k → k≠0 →
      (∀ i, p i≠i) → ∀ i, p i=i+k := by decide +kernel
  rw [val,enumerate π k at0 hk (fun j eq => hk (free j eq))]

private theorem cubic_lifts_injective (K : IntermediateField ℚ ℂ) {H : ℂ} (gen : ℚ⟮H⟯=K)
    (φ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)) (lift : ∀ i (x : K), τ i x=φ i x) :
    Function.Injective (fun i => τ i H) := by
  subst K
  intro i j eq
  apply φ.injective
  apply adjoin_algHom_ext ℚ
  rintro _ ⟨rfl⟩
  simpa only [←lift] using eq

private theorem cubic_reindexed_congruence (hu : e 0=fusionUnitClass ℂ)
    (F : Parameters.CubicFrame (Parameters.read (signedTensor sd e)) (fun i => positiveLiftDimension sd (e i)))
    (K : IntermediateField ℚ ℂ) [IsGalois ℚ K]
    (af : adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i)))=K)
    (hm : signedSquaredDimension sd∈K) (dm : (fusionGlobalFPDim (C:=C) ℂ:ℂ)∈K)
    (φ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)) (lift : ∀ i (x : K), τ i x=φ i x)
    (g h v : ℂ ≃ₐ[ℚ] ℂ) :
    let E := signedSquaredDimension sd
    let D := (fusionGlobalFPDim (C:=C) ℂ:ℂ)
    ∃ n : ℤ, (∑ i, τ i ((g E / h E - 1) / v D))=n := by
  intro E D
  let σ := h.trans g.symm
  let υ := v.trans g.symm
  obtain ⟨n,hn⟩ := cubic_galois_pairing_congruence sd e hu F σ υ
  have mem (z : ℂ) (hz : z∈K) (δ : ℂ ≃ₐ[ℚ] ℂ) : δ z∈K :=
    δ.restrictNormal_commutes K ⟨z,hz⟩ ▸ ((δ.restrictNormal K) ⟨z,hz⟩).2
  let z : K := ⟨(E/σ E-1)/υ D,K.div_mem (K.sub_mem (K.div_mem hm (mem _ hm σ)) K.one_mem) (mem _ dm υ)⟩
  have res (x : K) : (g.restrictNormal K x:ℂ)=g x := g.restrictNormal_commutes K x
  obtain ⟨π,perm⟩ := F.reindex_values K af (φ.trans (embeddingShift K g)) (fun i => g.trans (τ i))
    (fun i x => by change τ i (g x)=φ i ((g.restrictNormal K) x);rw [←res x,lift])
  have gz : g (z:ℂ)=(g E / h E - 1) / v D := by simp [z,σ,υ]
  refine ⟨n,?_⟩
  rw [←gz]
  change (∑ i,(g.trans (τ i)) (z:ℂ))=_
  simp_rw [perm]
  exact (Equiv.sum_comp π (fun i => F.τ i (z:ℂ))).trans hn

/-- Positivity and the reciprocal sum transported to an arbitrary numbering
of the embeddings. Only orthogonality of the cubic frame is used. -/
private theorem cubic_reciprocal_orbit {P : Parameters} {d : Fin 4 → ℂ} (F : Parameters.CubicFrame P d)
    (ch : P.IsCharacter d) (K : IntermediateField ℚ ℂ) (gen : adjoin ℚ (Set.range d)=K)
    (H : ℂ) (mass : (∑ i,d i^2)=H) (full : ℚ⟮H⟯=K) (hm : H∈K)
    (φ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)) (lift : ∀ i (x : K), τ i x=φ i x) :
    let v i := (τ i H).re
    (∀ i,(v i:ℂ)=τ i H) ∧ (∀ i,0<v i) ∧ 1/(F.rationalCodegree:ℝ)+(∑ i,(v i)⁻¹)=1 := by
  intro v
  obtain ⟨real,pos,_,sum,_⟩ := F.conjugate_codegrees ch (by rw [mass,gen,full])
  rw [mass] at real pos sum
  obtain ⟨π,p⟩ := F.reindex_values K gen φ τ lift
  have h (i) : τ i H=F.τ (π i) H := p i ⟨H,hm⟩
  simp only [v,h,Equiv.sum_comp π (fun j => ((F.τ j H).re)⁻¹)]
  exact ⟨fun i => real _,fun i => pos _,sum⟩

include sd in
/-- If every conjugate of the dimension is strictly below the Perron dimension, the Perron field cannot be cubic. The
two nontrivial cyclic translations contradict the integral trace pairing
in (3.6), with no cutoff on its Frobenius–Perron dimension. -/
theorem cubic_pairing_excludes_strict (hu : e 0=fusionUnitClass ℂ)
    (strict : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, (σ (signedSquaredDimension sd)).re < fusionGlobalFPDim (C := C) ℂ)
    (deg : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=3) : False := by
  let D := (fusionGlobalFPDim (C:=C) ℂ:ℂ)
  let E := signedSquaredDimension sd
  let K := ℚ⟮D⟯
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (show 0<Module.finrank ℚ K by rw [deg];decide)
  have same : signedDimensionField sd=K := (cubic_dimension_fields sd (by simpa using Fintype.card_congr e.symm) deg).2
  let : IsGalois ℚ K := perronField_galois_of_eq sd same
  have gen : ℚ⟮E⟯=K := signed_codegree_cubic_of_degree sd e hu deg
  have dm : D∈K := mem_adjoin_simple_self ℚ D
  have em : E∈K := gen ▸ mem_adjoin_simple_self ℚ E
  let ek : K := ⟨E,em⟩
  obtain ⟨φ,ξ,τ,γ,fix,id0,shift,maximal,idE,_,_⟩ := cubic_aligned_lifts K deg ek
  let η i := γ.trans (τ i)
  let X i := (τ i D).re
  let Y i := (η i E).re
  let q i := (Y i)⁻¹
  let a i := Y i / X i
  obtain ⟨dc,ac,df,af,dnz,enz⟩ := cubic_dimension_rows_of_degree sd e hu deg
  obtain ⟨F⟩ := Parameters.cubic_frame _ dc (df ▸ deg) dnz
  obtain ⟨G⟩ := Parameters.cubic_frame _ ac (af ▸ deg) enz
  have mass : (∑ i,positiveLiftDimension sd (e i)^2)=E := e.sum_comp (fun i => positiveLiftDimension sd i^2)
  obtain ⟨cx,xp,xs⟩ := cubic_reciprocal_orbit F dc K df D (cubic_ordinary_mass e) rfl dm φ τ fix
  obtain ⟨cy,yp,_⟩ := cubic_reciprocal_orbit G ac K af E mass gen em ξ η shift
  have fx (i) : (X i:ℂ)=τ i D := cx i
  have fy (i) : (Y i:ℂ)=τ i (γ E) := cy i
  have x0 : (X 0:ℂ)=D := (fx 0).trans (id0 ⟨D,dm⟩)
  have y0 : (Y 0:ℂ)=γ E := (fy 0).trans idE
  have ge : γ E∈K := γ.restrictNormal_commutes K ek ▸ ((γ.restrictNormal K) ek).2
  let A := γ E / D
  have am : A∈K := K.div_mem ge dm
  have av (i) : (a i:ℂ)=τ i A := by simp only [a,A,Complex.ofReal_div,fx,fy,map_div₀]
  have a0 : (a 0:ℂ)=A := (av 0).trans (id0 ⟨A,am⟩)
  have ap (i) : 0<a i := div_pos (yp i) (xp i)
  have small : a 0<1 := by
    apply (div_lt_one (xp 0)).mpr
    rw [show Y 0=(γ E).re from congrArg Complex.re idE]
    exact (strict γ).trans_eq (congrArg Complex.re x0).symm
  have agen : ℚ⟮A⟯=K := by
    have incl : ℚ⟮A⟯≤K := adjoin_simple_le_iff.mpr am
    have dvd := finrank_dvd_of_le_right incl
    rw [show Module.finrank ℚ K=3 from deg] at dvd
    rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ dvd with one|three
    · obtain ⟨r,hr⟩ := adjoin_simple_eq_bot_iff.mp (finrank_eq_one_iff.mp one)
      change (r:ℂ)=A at hr
      have int : IsIntegral ℤ (r:ℂ) := hr.symm ▸ conjugate_perron_quotient sd γ
      have ir : IsIntegral ℤ r := (isIntegral_algebraMap_iff (B:=ℂ)).mp int
      obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ir
      change (z:ℚ)=r at hz
      have za : (z:ℝ)=a 0 := by
        apply Complex.ofReal_injective
        rw [a0,←hr,←hz];norm_cast
      have zpos : 0<z := by exact_mod_cast ((ap 0).trans_eq za.symm)
      have zlt : z<1 := by exact_mod_cast (za.trans_lt small)
      omega
    · exact eq_of_le_of_finrank_le incl (by rw [three,deg])
  have yi : Function.Injective Y := by
    intro i j eq
    apply cubic_lifts_injective K gen ξ η shift
    exact (cy i).symm.trans ((congrArg ((↑):ℝ→ℂ) eq).trans (cy j))
  have ai : Function.Injective a := by
    intro i j eq
    apply cubic_lifts_injective K agen φ τ fix
    exact (av i).symm.trans ((congrArg ((↑):ℝ→ℂ) eq).trans (av j))
  have qmin (i) (ne : i≠0) : q 0<q i := by
    apply (inv_lt_inv₀ (yp 0) (yp i)).mpr
    exact lt_of_le_of_ne ((maximal i).trans_eq (congrArg Complex.re idE).symm) (yi.ne ne)
  have amin (i) (ne : i≠0) : a 0<a i := by
    apply lt_of_le_of_ne _ (ai.ne ne.symm)
    have h := sphericalization_galois_ratio_le sd γ (τ i)
    change (γ E / τ i (γ E)).re ≤ (D / τ i D).re at h
    rw [←fy,←fx,←x0,←y0,←Complex.ofReal_div,←Complex.ofReal_div,Complex.ofReal_re,Complex.ofReal_re] at h
    exact (div_le_div_iff₀ (xp 0) (xp i)).mpr (by linarith only [(div_le_div_iff₀ (yp i) (xp i)).mp h])
  obtain ⟨k,decreases⟩ := cubic_cyclic_pairing_decreases q a qmin amin
  have pair (i) : q i*a i=(X i)⁻¹ := by
    have y : Y i≠0 := (yp i).ne'
    simp [q,a,div_eq_mul_inv,y]
  obtain ⟨n,trace⟩ := cubic_reindexed_congruence sd e hu G K af em dm φ τ fix (γ.trans (τ k)) γ (τ k)
  have term (i) : τ i (((γ.trans (τ k)) E / γ E - 1)/τ k D)=
      ((q i*a (i+k) - (X (i+k))⁻¹:ℝ):ℂ) := by
    change τ i ((τ k (γ E)/γ E-1)/τ k D)=_
    rw [map_div₀,map_sub,map_div₀,map_one,cubic_lifts_translate K φ τ fix id0 k i ⟨γ E,ge⟩,
      cubic_lifts_translate K φ τ fix id0 k i ⟨D,dm⟩,←fy,←fy,←fx]
    dsimp [q,a]
    push_cast
    ring
  change (∑ i,τ i (((γ.trans (τ k)) E / γ E - 1)/τ k D))=(n:ℂ) at trace
  simp_rw [term] at trace
  have total : (∑ i,(X (i+k))⁻¹)=∑ i,(X i)⁻¹ := Equiv.sum_comp (Equiv.addRight k) (fun i => (X i)⁻¹)
  have h : (∑ i,q i*a (i+k)) - (∑ i,(X i)⁻¹)=(n:ℝ) := by
    simpa only [Complex.re_sum,Complex.ofReal_re,Complex.intCast_re,Finset.sum_sub_distrib,total] using
      congrArg Complex.re trace
  simp_rw [pair] at decreases
  have fp : (0:ℝ)<F.rationalCodegree := by exact_mod_cast F.rationalCodegree_pos.1
  have positive : 0≤∑ i,q i*a (i+k) := Finset.sum_nonneg fun i _ => (mul_pos (inv_pos.mpr (yp i)) (ap _)).le
  have above : -1<n := by exact_mod_cast (show (-1:ℝ)<n by linarith only [xs,h,positive,one_div_pos.mpr fp])
  have below : n<0 := by exact_mod_cast (show (n:ℝ)<0 by linarith only [h,decreases])
  omega

include sd in
/-- The nonspherical specialization of the cubic field argument. -/
theorem cubic_pairing_excludes (hu : e 0=fusionUnitClass ℂ)
    (ns : ¬AdmitsSphericalStructure C)
    (deg : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=3) : False :=
  cubic_pairing_excludes_strict sd e hu (fun σ => (conjugate_signed_dimension_bounds sd σ ns).2.2) deg

end CatLib.RankFour
