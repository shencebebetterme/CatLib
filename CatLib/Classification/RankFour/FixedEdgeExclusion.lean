/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:17:13 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FixedEdgeDimensions

/-! # Exclusion of every self-dual fixed-action edge -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter SelfDualSphericalization FixedEdge
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

private theorem integral_edge_root {m : ℕ} {k : ℤ} (eqn : k^2=6+(m:ℤ)*k) :
    m=5 ∨ k=3 ∨ k= -2 := by
  have div : k∣6 := ⟨k-m,by linear_combination -eqn⟩
  have size := Int.natAbs_le_of_dvd_ne_zero div (by decide)
  have bound : -6≤k ∧ k≤6 := by omega
  obtain ⟨lo,hi⟩ := bound
  interval_cases k
  all_goals norm_num at *
  all_goals omega

private theorem integer_denominator {a b : ℤ} (nz : b≠0) (int : IsIntegral ℤ ((a:ℂ)/b)) : b∣a := by
  have rat : IsIntegral ℤ ((a:ℚ)/b) := (isIntegral_algebraMap_iff (B:=ℂ)).mp (by simpa using int)
  obtain ⟨k,h⟩ := IsIntegrallyClosed.isIntegral_iff.mp rat
  change (k:ℚ)=(a:ℚ)/b at h
  have eq := (eq_div_iff (by exact_mod_cast nz : (b:ℚ)≠0)).mp h
  exact ⟨k,by exact_mod_cast (eq.symm.trans (mul_comm (k:ℚ) b))⟩

/-- The self-dual fixed-action edge is impossible for every parameter.
For irrational Y-dimension, the summands associated to formal codegrees
two and three each contain g. Together they exceed the allowed twist-one
mass of I(g). Integral roots give dimension 42 or a nonintegral quotient. -/
theorem fixed_edge_exclusion {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (p : PivotalStructure C) (hs : p.IsSpherical) {m : ℕ}
    (ht : categoryTable ℂ e=fixedInvolutionTable 1 0 2 m) : False := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨s,sq,row⟩ := FixedEdge.pivotal_row e hu ht p hs
  obtain ⟨B,sizes⟩ := FixedEdge.central_pair e hu ht sd p hs
  let G := ∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2
  have global : G=6+(s:ℂ)^2 := by
    rw [show G=∑ k,pivotalDimension ℂ p (e k).rep^2 from (e.sum_comp _).symm,Fin.sum_univ_four]
    norm_num [row,Matrix.cons_val]
  have int : IsIntegral ℤ (s:ℂ) := by
    have h := pivotalDimension_isIntegral ℂ p (e 3).rep
    rw [row] at h
    exact h
  by_cases fixed : ∀ τ : ℂ ≃ₐ[ℚ] ℂ,τ (s:ℂ)=(s:ℂ)
  · obtain ⟨k,hk⟩ := integer_of_fixed_complex int fixed
    have realK : (k:ℝ)=s := by exact_mod_cast hk
    have kk : k^2=6+(m:ℤ)*k := by rw [←realK] at sq;exact_mod_cast sq
    rcases integral_edge_root kk with rfl | k3 | km
    · exact FortyTwo.exclusion p hs sd e hu ht
    · have f := sizes false
      change _=G/2 at f
      have h := pivotalDimension_isIntegral ℂ p (B false).1.rep.1
      rw [f,global,←hk,k3] at h
      exact (by decide : ¬(2:ℤ)∣15) (integer_denominator (by decide) (by norm_num at h ⊢;exact h))
    · have f := sizes true
      change _=G/3 at f
      have h := pivotalDimension_isIntegral ℂ p (B true).1.rep.1
      rw [f,global,←hk,km] at h
      exact (by decide : ¬(3:ℤ)∣10) (integer_denominator (by decide) (by norm_num at h ⊢;exact h))
  push Not at fixed
  obtain ⟨τ,move⟩ := fixed
  obtain ⟨E⟩ := positive_conjugate sq τ move
  let d (i : SimpleClass C) : ℝ := ![1,1,2,E.y] (e.symm i)
  have val (i : SimpleClass C) : E.σ (pivotalDimension ℂ p i.rep)=(d i:ℂ) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [row]
    simp only [d,e.symm_apply_apply]
    fin_cases j <;> simp [Matrix.cons_val,E.value,map_ofNat]
  have pos (i : SimpleClass C) : 0≤d i := by
    obtain ⟨j,rfl⟩ := e.surjective i
    fin_cases j <;> norm_num [d,Matrix.cons_val,E.pos.le]
  let D := 12+(m:ℝ)*E.y
  have Dpos : 0<D := by dsimp [D];linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) E.pos.le]
  have eqy : E.y^2=6+(m:ℝ)*E.y := by
    have cs : (s:ℂ)^2=6+(m:ℂ)*(s:ℂ) := by exact_mod_cast sq
    have mapped := congrArg E.σ cs
    simp only [map_add,map_mul,map_pow,map_ofNat,map_natCast,E.value] at mapped
    exact_mod_cast mapped
  have eqG : E.σ G=(D:ℂ) := by rw [global,map_add,map_pow,map_ofNat,E.value];norm_cast;dsimp [D];linarith
  let M (i : Fin 4) (b : SimpleClass (Center C)) := restrictionCoeff ℂ (Center.forget C) (e i) b
  let cb (t : Bool) : SimpleClass (Center C) := (B t).1
  have comm (i j k : SimpleClass C) : fusionMultiplicity ℂ i.rep j.rep k.rep=fusionMultiplicity ℂ j.rep i.rep k.rep :=
    (fusionMultiplicity_swap_last _ _ _ (sd i).some).trans
      ((fusionMultiplicity_swap_outer _ _ _ (sd k).some).trans (fusionMultiplicity_swap_last _ _ _ (sd j).some))
  have unit (t : Bool) : M 0 (cb t)=1 := by
    have adj := adjoint_multiplicity ℂ (inductionAdjunction (C:=C) ℂ).2 (e 0) (cb t)
    rw [←show _=M 0 (cb t) from adj,hu]
    let iso := (inductionAdjunction (C:=C) ℂ).1.mapIso (fusionUnitClassRepIso (C:=C) ℂ)
    have h := (InducedUnit.multiplicities p comm).2 (cb t)
    simp only [show cb t ∈ inducedUnitSupport (C:=C) from (B t).2,ite_true] at h
    exact ((Linear.homCongr ℂ (Iso.refl (cb t).rep) iso).finrank_eq).trans h
  have dim (t : Bool) : restrictedDimension d (cb t)=D/(if t then 3 else 2) := by
    apply Complex.ofReal_injective
    rw [←restrictedDimension_eq p E.σ val]
    have h := congrArg E.σ (sizes t)
    change E.σ _=E.σ (G/_) at h
    rw [map_div₀,eqG] at h
    cases t <;> simpa [cb,map_ofNat] using h
  have forced (t : Bool) : 1≤M 1 (cb t) := by
    let a := M 1 (cb t)
    let b := M 2 (cb t)
    let c := M 3 (cb t)
    let q : ℕ := if t then 3 else 2
    have qpos : 0<(q:ℝ) := by cases t <;> norm_num [q]
    have exp : 1+(a:ℝ)+2*(b:ℝ)+(c:ℝ)*E.y=D/q := by
      have hh := dim t
      rw [restrictedDimension,←e.sum_comp,Fin.sum_univ_four] at hh
      change (M 0 (cb t):ℝ)*d (e 0)+(a:ℝ)*d (e 1)+(b:ℝ)*d (e 2)+(c:ℝ)*d (e 3)=D/_ at hh
      simpa [d,unit,q,Matrix.cons_val,mul_comm] using hh
    have expr : ((q*(1+a+2*b):ℕ):ℝ)+((q*c:ℕ):ℝ)*E.y=12+(m:ℝ)*E.y := by
      have h := (eq_div_iff qpos.ne').mp exp
      push_cast
      dsimp [D] at h
      linear_combination h
    have compare := E.compare (a:=(q*(1+a+2*b):ℕ)) (b:=(q*c:ℕ)) (c:=12) (f:=m) (by exact_mod_cast expr)
    have coeff : q*(1+a+2*b)=12 := by exact_mod_cast compare.1
    change 1≤a
    cases t <;> norm_num [q] at coeff <;> omega
  let f (b : SimpleClass (Center C)) := (M 1 b:ℝ)*restrictedDimension d b
  have nn (b) : 0≤f b := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pos i))
  let U := inducedUnitSupport (C:=C)
  have part : ({cb false,cb true} : Finset _)⊆U := by
    intro j hj;rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (B false).2
    · exact Finset.mem_singleton.mp hj ▸ (B true).2
  have diff : cb false≠cb true := fun eq => Bool.false_ne_true (B.injective (Subtype.ext eq))
  have lower := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) part (fun j _ _ => nn j)
  rw [Finset.sum_pair diff] at lower
  have a : D/2≤f (cb false) := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ)≤M 1 (cb false) by exact_mod_cast forced false) (show 0≤D/2 by positivity)
    simpa [f,dim] using h
  have b : D/3≤f (cb true) := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ)≤M 1 (cb true) by exact_mod_cast forced true) (show 0≤D/3 by positivity)
    simpa [f,dim] using h
  have half := inducedUnit_half_mass p hs E.σ val pos (e 1) (hu ▸ e.injective.ne (by decide : (1:Fin 4)≠0))
  change 2*(∑ b∈U,f b)≤d (e 1)*(∑ i,d i^2) at half
  have total : (∑ i,d i^2)=D := by rw [←e.sum_comp,Fin.sum_univ_four];norm_num [d,D,Matrix.cons_val,eqy];ring
  rw [total,show d (e 1)=1 by simp [d],one_mul] at half
  linarith only [lower,a,b,half,Dpos]

end CatLib.RankFour
