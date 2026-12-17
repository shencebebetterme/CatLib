/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:47:21 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.DualPairFirstMomentBounds
public import CatLib.Classification.RankFour.DualPairPivotalRow
public import CatLib.FusionCategory.Center.CodegreeFirstMoment
public import CatLib.NumberTheory.FixedIntegers

/-! # The two dual-pair families of rank four

The reciprocal codegree identity is enough in the integral case. In the
quadratic case central induction bounds the norm of the quotient by the
repeated codegree. The first twist moment bounds the conjugate global
dimension from below. Together these force repeated codegree three or four.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.DualPairCover
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter CharacterProjector PairForm
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

private theorem mass_pos {P : PairForm} (r : P.RealRow) : 0<r.mass := by
  dsimp [RealRow.mass]; positivity

private theorem fixed_mass_bound {P : PairForm} (r : P.RealRow)
    (int : IsIntegral ℤ (r.mass:ℂ)) (top : (P.g:ℝ)≤r.mass)
    (fix : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ (r.mass:ℂ)=(r.mass:ℂ)) : P.g<8 := by
  obtain ⟨n,nv⟩ := integer_of_fixed_complex int fix
  have nr : (n:ℝ)=r.mass := by exact_mod_cast nv
  let t : ℤ := 4+(P.a+2*P.d)^2+2*(P.b+P.e+P.f)^2
  have tr : r.mass+r.complementaryMass=(t:ℝ) := r.sum_masses
  have dr : ((t-n:ℤ):ℝ)=r.complementaryMass := by push_cast; linarith
  have lt : (1:ℤ)<t-n := by exact_mod_cast (dr ▸ r.complementary_one_lt)
  have two : 2≤r.complementaryMass := by rw [←dr]; exact_mod_cast (show 2≤t-n by omega)
  have rd := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) two
  by_contra! high
  have h : 8≤(P.g:ℝ) := by exact_mod_cast high
  have rg := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) h
  have rD := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) (h.trans top)
  have recip := r.complementary_reciprocal
  rw [show 2/(P.g:ℝ)=2*(1/(P.g:ℝ)) by ring] at recip
  linarith only [recip,rd,rg,rD]

/-- For every spherical realization the integer codegree of the nonreal
characters is three or four. -/
theorem ordinary_repeated_three_or_four (x : Fin 4 ≃ SimpleClass C) (unit : x 0=fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i)=x (pairDual i)) (P : PairForm)
    (tab : ∀ i j k, (categoryTable ℂ x i j k:ℤ)=P.table i j k)
    (p : PivotalStructure C) (hs : p.IsSpherical) : P.g=3 ∨ P.g=4 := by
  obtain ⟨v,w,_,_,row,Dval,_⟩ := ordinary_coordinates C x unit dual P tab
  let r : P.RealRow := ⟨v,w,row⟩
  have D : fusionGlobalFPDim (C:=C) ℂ=r.mass := Dval
  have int : IsIntegral ℤ (r.mass:ℂ) := by rw [←D]; exact (globalFPDim_integral C).map Complex.ofRealHom.toIntAlgHom
  have top : (P.g:ℝ)≤r.mass := D ▸ (pairCodegree_le_globalFPDim C x P tab)
  apply repeated_three_or_four
  by_cases fix : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ (r.mass:ℂ)=(r.mass:ℂ)
  · exact fixed_mass_bound r int top fix
  push Not at fix
  obtain ⟨τ,moved⟩ := fix
  obtain ⟨s,sval⟩ := pivotal_real_coordinates x unit dual P tab p hs
  obtain ⟨σ,sv,sw⟩ := positive_embedding_of_moved P r s τ moved
  let E := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2
  have Eσ : σ E=(r.mass:ℂ) := by
    dsimp only [E]
    rw [←x.sum_comp,Fin.sum_univ_four]
    simp [sval,Matrix.cons_val,RealRow.mass,sv,sw]
    ring
  have τD : τ (r.mass:ℂ)=(r.complementaryMass:ℂ) := by
    obtain h|h := r.equal_or_complementary (r.gal τ.toRingEquiv)
    · apply (moved ?_).elim
      exact (r.gal_mass τ.toRingEquiv).symm.trans (by simp [RealRow.mass,h.1,h.2])
    · exact (r.gal_mass τ.toRingEquiv).symm.trans (by simp [RealRow.mass,RealRow.complementaryMass,h.1,h.2])
  have Eτ : (σ.trans τ) E=(r.complementaryMass:ℂ) := by change τ (σ E)=_; rw [Eσ,τD]
  obtain ⟨Y,hy⟩ := dimension_div_ordinary_repeated x unit P tab p hs
  have intE : IsIntegral ℤ (E/(P.g:ℂ)) := hy ▸ pivotalDimension_isIntegral ℂ p Y
  have conj (ρ : ℂ ≃ₐ[ℚ] ℂ) : IsIntegral ℤ (ρ E/(P.g:ℂ)) := by
    simpa using intE.map (ρ.toAlgHom.restrictScalars ℤ)
  have iD := conj σ
  have id := conj (σ.trans τ)
  rw [Eσ] at iD
  rw [Eτ] at id
  have norm := dualPair_norm_ge (mass_pos r) (lt_trans zero_lt_one r.complementary_one_lt)
    (show 2<P.g by have := P.g_ge; omega) r.sum_masses r.complementary_reciprocal (by
      push_cast; exact iD.mul id)
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  have atom := conjugate_dimension_first_moment p hs σ (σ.trans τ)
    (lt_trans zero_lt_one r.complementary_one_lt).ne' Eσ Eτ
  have gp : (0:ℝ)<P.g := by exact_mod_cast (show 0<P.g by have := P.g_ge; omega)
  exact_mod_cast dualPair_repeated_lt_eight (lt_trans zero_lt_one r.complementary_one_lt)
    gp top r.complementary_reciprocal norm atom

/-- Up to labeling the invertibles, every spherical category with a dual
pair has either the C₃ near-group table or the one-parameter S table. -/
theorem two_families (x : Fin 4 ≃ SimpleClass C) (unit : x 0=fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i)=x (pairDual i))
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    (∃ m : ℕ, categoryTable ℂ x=dualPairTable m 1 0 0 0 1) ∨
    (∃ m : ℕ, categoryTable ℂ x=dualPairTable 0 0 0 1 m m) := by
  obtain ⟨P,tab⟩ := exists_ordinary_form C x unit dual
  obtain ⟨v,w,hv,hw,row,_⟩ := ordinary_coordinates C x unit dual P tab
  have small := ordinary_repeated_three_or_four x unit dual P tab p hs
  rcases dualPair_small_codegree P.associative v w hv hw row small with h|h
  · left
    let m := categoryTable ℂ x 1 1 1
    have hm : (m:ℤ)=P.a := by simpa [m,PairForm.table,dualPairTable] using tab 1 1 1
    refine ⟨m,?_⟩
    funext i j k
    have eq := tab i j k
    rw [PairForm.table,←hm,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1] at eq
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simpa [dualPairTable,Matrix.cons_val] using eq
  · right
    let m := categoryTable ℂ x 2 2 2
    have hm : (m:ℤ)=P.e := by simpa [m,PairForm.table,dualPairTable] using tab 2 2 2
    refine ⟨m,?_⟩
    funext i j k
    have eq := tab i j k
    rw [PairForm.table,h.1,h.2.1,h.2.2.1,h.2.2.2.1,←h.2.2.2.2.1,←hm] at eq
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simpa [dualPairTable,Matrix.cons_val] using eq

end CatLib.RankFour.DualPairCover
