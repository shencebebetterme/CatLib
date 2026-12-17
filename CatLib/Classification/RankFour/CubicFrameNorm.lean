/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:43:04 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicRationalExclusion
public import CatLib.Classification.RankFour.CubicNormData

/-! # Normalized norm and trace of an actual cubic character orbit -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.Parameters
open IntermediateField Polynomial
open scoped IntermediateField Classical

/-- The three real conjugates are positive and distinct; together with the
rational character they satisfy the reciprocal-codegree identity. -/
theorem CubicFrame.conjugate_codegrees {P : Parameters} {d : Fin 4 → ℂ}
    (F : CubicFrame P d) (char : P.IsCharacter d)
    (gen : ℚ⟮∑ i,d i^2⟯=adjoin ℚ (Set.range d)) :
    let H := ∑ i,d i^2
    let r := (∑ i,F.r i^2).natAbs
    let v (j : Fin 3) := (F.τ j H).re
    (∀ i,(v i:ℂ)=F.τ i H) ∧ (∀ i,0<v i) ∧ Function.Injective v ∧
      (1:ℝ)/r+∑ j,(v j)⁻¹=1 ∧ ∀ i,v i≠r := by
  let K := adjoin ℚ (Set.range d)
  let H := ∑ i,d i^2
  let u := ∑ i,F.r i^2
  let r := u.natAbs
  let v (j : Fin 3) := (F.τ j H).re
  have up : 0<u := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0,Finset.mem_univ _,by simp [F.rational.1]⟩
  have ru : (r:ℤ)=u := Int.natAbs_of_nonneg up.le
  have rcomplex : (r:ℂ)=∑ i,(F.r i:ℂ)^2 := by exact_mod_cast ru
  have hc (j) : P.IsCharacter (fun i => F.τ j (d i)) :=
    ⟨by simp [char.1],fun i l => by simpa using congrArg (F.τ j) (char.2 i l)⟩
  have p (j) : 0<∑ i,(F.τ j (d i)).re^2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨0,Finset.mem_univ _,by simp [char.1]⟩
  have eq (j) : ((∑ i,(F.τ j (d i)).re^2:ℝ):ℂ)=F.τ j H := by
    simp only [H,map_sum,map_pow,Complex.ofReal_sum,Complex.ofReal_pow,(hc j).real]
  have vc (j) : (v j:ℂ)=F.τ j H := by dsimp [v]; rw [←eq,Complex.ofReal_re]
  have pos (j) : 0<v j := by
    change 0<(F.τ j H).re
    rw [←eq,Complex.ofReal_re];exact p j
  have inj : Function.Injective v := by
    intro i j z
    have eqH : F.τ i H = F.τ j H := (vc i).symm.trans ((congrArg Complex.ofReal z).trans (vc j))
    have same : (F.τ i).toAlgHom.comp ℚ⟮H⟯.val=(F.τ j).toAlgHom.comp ℚ⟮H⟯.val := by
      apply adjoin_algHom_ext ℚ
      rintro _ (rfl : _ = _)
      exact eqH
    apply F.σ.injective
    ext k
    let t : ℚ⟮H⟯ := ⟨k.val,by rw [show ℚ⟮H⟯=K from gen];exact k.2⟩
    exact (F.lift_eq i k).symm.trans ((congrArg (fun φ : ℚ⟮H⟯ →ₐ[ℚ] ℂ => φ t) same).trans (F.lift_eq j k))
  have recip : (1:ℝ)/r+∑ j,(v j)⁻¹=1 := by
    have col := character_weighted_columns 0 (cubicCharacterMatrix F.r F.τ d) F.unit
      (cubicCodegrees F.r F.τ d) F.diag F.nz F.orthogonal 0
    simp only [F.unit] at col
    rw [Fin.sum_univ_succ] at col
    change 1/(∑ i,(F.r i:ℂ)^2)+(∑ j,1/(F.τ j H))=1 at col
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,
      Complex.ofReal_sum,Complex.ofReal_inv,rcomplex,vc,one_div] using col
  refine ⟨vc,pos,inj,recip,?_⟩
  intro i eqr
  change v i=r at eqr
  have hr : H=(r:ℂ) := (F.τ i).injective ((vc i).symm.trans (by rw [eqr,map_natCast];norm_cast))
  have same (j) : v j=r := by dsimp [v];rw [hr,map_natCast,Complex.natCast_re]
  exact (by decide : (0:Fin 3)≠1) (inj ((same 0).trans (same 1).symm))

/-- For the three conjugates of a generating cubic formal codegree, the
trace is a multiple of the complementary rational codegree, and the norm
is that rational codegree cubed times a square. -/
theorem CubicFrame.normalized_codegrees {P : Parameters} {d : Fin 4 → ℂ}
    (F : CubicFrame P d) (char : P.IsCharacter d)
    (deg : Module.finrank ℚ (adjoin ℚ (Set.range d))=3)
    [IsGalois ℚ (adjoin ℚ (Set.range d))]
    (gen : ℚ⟮∑ i,d i^2⟯=adjoin ℚ (Set.range d)) (dn : CatLib.IsDNumber (∑ i,d i^2)) :
    let r := (∑ i,F.r i^2).natAbs
    let v (j : Fin 3) := (F.τ j (∑ i,d i^2)).re
    ∃ A s : ℕ,0<A ∧ 0<s ∧ (∑ i,v i)=(r:ℝ)*A ∧ (∏ i,v i)=(r:ℝ)^3*s^2 ∧
      ∀ i,(v i/r)^3-A*(v i/r)^2+((r:ℝ)-1)*s^2*(v i/r)-s^2=0 := by
  let K := adjoin ℚ (Set.range d)
  let x (i : Fin 4) : K := ⟨d i,subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  let H := ∑ i,d i^2
  let u := ∑ i,F.r i^2
  let r := u.natAbs
  let v (j : Fin 3) := (F.τ j H).re
  have up : 0<u := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0,Finset.mem_univ _,by simp [F.rational.1]⟩
  have ru : (r:ℤ)=u := Int.natAbs_of_nonneg up.le
  have rp : 0<r := by omega
  have rrat : (r:ℚ)=∑ i,(F.r i:ℚ)^2 := by exact_mod_cast ru
  obtain ⟨vc,pos,inj,recip,_⟩ := F.conjugate_codegrees char gen
  change ∀ j,(v j:ℂ)=F.τ j H at vc
  have integral : IsIntegral ℤ H := dn.choose
  let g := minpoly ℤ H
  have gp : g.natDegree=3 := by
    have base := IntermediateField.adjoin.finrank (integral.tower_top (A:=ℚ))
    rw [show ℚ⟮H⟯=K from gen,show Module.finrank ℚ K=3 from deg] at base
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ integral,
      natDegree_map_eq_of_injective (f:=algebraMap ℤ ℚ) (Int.cast_injective (α:=ℚ))] at base
    exact base.symm
  have roots (j) : aeval (v j) g=0 := by
    apply Complex.ofReal_injective
    change algebraMap ℝ ℂ (aeval (v j) g)=_
    rw [←aeval_algebraMap_apply,show (algebraMap ℝ ℂ) (v j)=F.τ j H from vc j]
    exact (aeval_algHom_apply ((F.τ j).toAlgHom.restrictScalars ℤ) H g).trans (by simp [g])
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (show 0<Module.finrank ℚ K by rw [deg];decide)
  have norm : (Algebra.norm ℚ (∑ i,x i^2):ℂ)=∏ i,F.τ i H := by
    change algebraMap ℚ ℂ (Algebra.norm ℚ (∑ i,x i^2))=_
    refine (Algebra.norm_eq_prod_embeddings ℚ ℂ _).trans ((F.σ.prod_comp _).symm.trans ?_)
    apply Finset.prod_congr rfl
    intro j _
    rw [←F.lift_eq]
    exact congrArg (F.τ j) (show ((∑ i,x i^2:K):ℂ)=H by simp [x,H])
  obtain ⟨n,square⟩ := F.discriminant_square char deg
  have sq : (n:ℝ)^2=(r:ℝ)*∏ j,v j := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_pow,Complex.ofReal_intCast,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_prod,vc,←norm]
    rw [←rrat] at square
    exact_mod_cast square
  apply cubic_normalized_coefficients (minpoly.monic integral) gp
    ((CatLib.isDNumber_iff_minpoly_coeff_dvd integral).mp dn) r rp v pos inj roots recip ⟨n,sq⟩

end CatLib.RankFour.Parameters
