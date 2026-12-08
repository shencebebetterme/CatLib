module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FixedDimensionRows
public import CatLib.Classification.RankFour.FixedQuadraticCriterion
public import CatLib.Classification.RankFour.QuadraticOrbitData

/-! # The unbounded fixed-invertible branch is spherical -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization IntermediateField
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The quadratic trace formula puts the conjugate back in the same field
and makes conjugation an involution there. -/
theorem trace_conjugate {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {τ : ℂ ≃+* ℂ}
    (pair : ∀ z : K, ((Algebra.trace ℚ K z:ℚ):ℂ)=(z:ℂ)+τ z ∧ ((Algebra.norm ℚ z:ℚ):ℂ)=(z:ℂ)*τ z)
    {z : ℂ} (hz : z∈K) : τ z ∈ K ∧ τ (τ z)=z := by
  let a := Algebra.trace ℚ K (⟨z,hz⟩ : K)
  have tr : (a:ℂ)=z+τ z := (pair ⟨z,hz⟩).1
  have eq : τ z = (a:ℂ)-z := by linear_combination -tr
  have other := congrArg τ tr
  simp only [map_ratCast,map_add] at other
  exact ⟨eq ▸ K.sub_mem (K.algebraMap_mem a) hz,by linear_combination tr-other⟩

/-- A nonunit invertible simple bounds the global dimension in a putative
nonspherical self-dual category of rank four. No assumptions on the character
field, the ordinary or signed characters, or the center are needed. -/
theorem nonspherical_invertible_globalFPDim_lt (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (inv : IsTensorInvertible (e 1).rep) (ns : ¬ AdmitsSphericalStructure C) :
    fusionGlobalFPDim (C := C) ℂ < 1000 := by
  let D := fusionGlobalFPDim (C := C) ℂ
  let E₀ := signedSquaredDimension sd
  let K := signedDimensionField sd
  let a (i : Fin 4) := positiveLiftDimension sd (e i)
  let b (i : Fin 4) := (fusionFPDim ℂ (e i).rep:ℂ)
  have hr : Fintype.card (SimpleClass C)=4 := by simpa using (Fintype.card_congr e).symm
  obtain ⟨s,S,O,sign,gen,st,ot⟩ := nonspherical_fixed_tables sd e hu inv ns
  obtain ⟨signed,ordinary,sm,om⟩ := fixed_dimension_rows sd e hu sign gen st ot
  change S.Character (a 2) (a 3) at signed
  change O.Character (b 2) (b 3) at ordinary
  change 2+a 2^2+a 3^2=E₀ at sm
  change 2+b 2^2+b 3^2=(D:ℂ) at om
  obtain ⟨irr,degree⟩ := nonspherical_fixed_quadratic_field sd e hu inv ns ordinary om
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  have Dmem : (D:ℂ) ∈ K := perron_mem_signedDimensionField sd
  have amem (i) : a i ∈ K := subset_adjoin ℚ _ ⟨e i,rfl⟩
  have bmem (i) : b i ∈ K := (adjoin_simple_le_iff.mpr Dmem) (fpDim_mem_perronField sd hr ns (e i))
  have Emem : E₀ ∈ K := sm ▸ K.add_mem (K.add_mem (K.natCast_mem 2) (K.pow_mem (amem 2) 2)) (K.pow_mem (amem 3) 2)
  obtain ⟨τ,move,pair⟩ := RankThree.quadratic_embedding_pair K degree Dmem irr
  have bmoved : b 2 ≠ τ (b 2) ∨ b 3 ≠ τ (b 3) := by
    by_contra! eq
    apply move
    rw [←om];simp [map_ofNat,←eq.1,←eq.2]
  have amoved : a 2 ≠ τ (a 2) ∨ a 3 ≠ τ (a 3) := by
    by_contra! eq
    let f := τ.toRatAlgEquiv.toLinearMap - (LinearMap.id : ℂ →ₗ[ℚ] ℂ)
    have incl : K.toSubalgebra.toSubmodule ≤ f.ker := by
      rw [signedDimensionField_span,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      obtain ⟨i,rfl⟩ := e.surjective i
      change τ (a i) - a i=0
      apply sub_eq_zero.mpr
      fin_cases i
      · change τ (positiveLiftDimension sd (e 0))=positiveLiftDimension sd (e 0)
        rw [hu,positiveLiftDimension_unit,map_one]
      · change τ (positiveLiftDimension sd (e 1))=positiveLiftDimension sd (e 1)
        rw [gen,map_intCast]
      · exact eq.1.symm
      · exact eq.2.symm
    exact move (sub_eq_zero.mp (show τ (D:ℂ)-(D:ℂ)=0 from incl Dmem))
  obtain ⟨σ,choice,order⟩ : ∃ σ : ℂ ≃+* ℂ, (σ=RingEquiv.refl ℂ ∨ σ=τ) ∧ (τ (σ E₀)).re ≤ (σ E₀).re := by
    by_cases le : (τ E₀).re≤E₀.re
    · exact ⟨RingEquiv.refl ℂ,Or.inl rfl,le⟩
    · refine ⟨τ,Or.inr rfl,?_⟩
      rw [(trace_conjugate pair Emem).2];exact (le_of_not_ge le)
  have smem {z : ℂ} (h : z∈K) : σ z∈K := by
    rcases choice with rfl|rfl
    · exact h
    · exact (trace_conjugate pair h).1
  let E := (σ E₀).re
  let E' := (τ (σ E₀)).re
  let D' := (τ (D:ℂ)).re
  have real {z : ℂ} (h : z.im=0) : (z.re:ℂ)=z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h)
  have Er : (E:ℂ)=σ E₀ := real (conjugate_signed_dimension_bounds sd σ.toRatAlgEquiv ns).1
  have E'r : (E':ℂ)=τ (σ E₀) := real (conjugate_signed_dimension_bounds sd (σ.trans τ).toRatAlgEquiv ns).1
  have D'r : (D':ℂ)=τ (D:ℂ) := real (globalFPDim_conjugate_positive sd τ).2
  let SC : FixedQuadraticRow S K τ E E' := {
    x := σ (a 2), y := σ (a 3), character := signed.map σ
    x_mem := smem (amem 2), y_mem := smem (amem 3)
    moved := by
      rcases choice with one|other
      · rw [one];exact amoved
      · rw [other];exact amoved.imp τ.injective.ne τ.injective.ne
    mass := by rw [Er,←sm];simp [map_ofNat]
    conjugate := by rw [E'r,←sm];simp [map_ofNat] }
  let OC : FixedQuadraticRow O K τ D D' := {
    x := b 2, y := b 3, character := ordinary, x_mem := bmem 2, y_mem := bmem 3
    moved := bmoved, mass := om, conjugate := by rw [D'r,←om];simp [map_ofNat] }
  have integral {m : ℤ} (h : IsIntegral ℤ (E₀/m)) : IsIntegral ℤ ((E:ℂ)/m) := by
    rw [Er]
    simpa using h.map (σ.toRatAlgEquiv.toAlgHom.restrictScalars ℤ)
  obtain ⟨k,kp,kn,⟨t,tr⟩,dp,_,ep,strict,_⟩ := quadratic_codegree_ratio sd ns σ.toRatAlgEquiv K τ pair Dmem (smem Emem)
  apply fixed_quadratic_bound_of_rows pair SC OC _ _ ep dp order strict kp kn tr
  · intro r t char
    exact integral (fixed_rational_codegree_quotient sd e hu true sign st char)
  · intro r t char
    exact integral (fixed_rational_codegree_quotient sd e hu false (s:=1) (Or.inl rfl) ot char)

/-- Intrinsic rank-four form of the dimension bound, with no chosen numbering
of the simple classes. -/
theorem nonspherical_invertible_dimension_bound (sd : SelfDualSimples C)
    (rank : Fintype.card (SimpleClass C)=4) (g : SimpleClass C) (nonunit : g ≠ fusionUnitClass ℂ)
    (inv : IsTensorInvertible g.rep) (ns : ¬ AdmitsSphericalStructure C) :
    fusionGlobalFPDim (C := C) ℂ < 1000 := by
  let base := (Fintype.equivFinOfCardEq rank).symm
  let f := (Equiv.swap 0 (base.symm (fusionUnitClass ℂ))).trans base
  have unit : f 0=fusionUnitClass ℂ := by simp [f]
  let j := f.symm g
  have j0 : j ≠ 0 := fun h => nonunit ((f.apply_symm_apply g).symm.trans ((congrArg f h).trans unit))
  let e := (Equiv.swap 1 j).trans f
  have eu : e 0=fusionUnitClass ℂ := by
    change f (Equiv.swap 1 j 0)=_
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 4)≠1) j0.symm,unit]
  have eg : e 1=g := by simp [e,j]
  exact nonspherical_invertible_globalFPDim_lt sd e eu (eg ▸ inv) ns

end CatLib.RankFour
