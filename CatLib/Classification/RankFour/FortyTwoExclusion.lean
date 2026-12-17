/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:03:34 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FortyTwoRows
public import CatLib.FusionCategory.Indicators.InvolutionMass
public import CatLib.FusionCategory.Center.NumberedInductionGram

/-! # Exclusion of the fixed-action candidate of global dimension 42 -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.FortyTwo
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter SelfDualSphericalization
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The low restriction rows of the integral 42-dimensional candidate give
W_g=20, W_Y=91, and Q_gY=3. The coupled inequality would require 308≤294. -/
theorem exclusion (p : PivotalStructure C) (hs : p.IsSpherical) (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ) (ht : categoryTable ℂ e=t) : False := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let U := inducedUnitSupport (C:=C)
  let n (i : Fin 4) (b : SimpleClass (Center C)) := restrictionCoeff ℂ (Center.forget C) (e i) b
  let d (i : SimpleClass C) : ℝ := v (e.symm i)
  have val (i : SimpleClass C) : (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) (pivotalDimension ℂ p i.rep)=(d i:ℂ) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    simp [d,spherical_dims p hs e hu ht]
  have pos (i : SimpleClass C) : 0<d i := by
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [d,Equiv.symm_apply_apply]
    fin_cases j <;> norm_num [v,Matrix.cons_val]
  have comm (i j k : SimpleClass C) : fusionMultiplicity ℂ i.rep j.rep k.rep=fusionMultiplicity ℂ j.rep i.rep k.rep :=
    (fusionMultiplicity_swap_last _ _ _ (sd i).some).trans
      ((fusionMultiplicity_swap_outer _ _ _ (sd k).some).trans (fusionMultiplicity_swap_last _ _ _ (sd j).some))
  have ucol (b : SimpleClass (Center C)) : n 0 b=if b∈U then 1 else 0 := by
    have adj := adjoint_multiplicity ℂ (inductionAdjunction (C:=C) ℂ).2 (e 0) b
    change _=n 0 b at adj
    rw [←adj,hu]
    let iso := (inductionAdjunction (C:=C) ℂ).1.mapIso (fusionUnitClassRepIso (C:=C) ℂ)
    exact ((Linear.homCongr ℂ (Iso.refl b.rep) iso).finrank_eq).trans ((InducedUnit.multiplicities p comm).2 b)
  obtain ⟨B,sizesB⟩ := constituents p hs sd e hu ht
  let L (j i : Fin 4) := n i (B j).1
  have sumU {A : Type} [AddCommMonoid A] (f : SimpleClass (Center C) → A) :
      ∑ b∈U,f b=∑ j,f (B j).1 := by
    rw [Finset.sum_subtype U (fun _ => Iff.rfl),←B.sum_comp]
  have gram (i j) : (∑ b,n i b*n j b)=∑ u, ∑ w, t i u w*t u j w := by
    simpa only [n,ht] using induction_gram_numbered e i j
  have col (i) : (∑ j,L j i)=(![4,2,3,5] : Fin 4 → ℕ) i := by
    have gg := gram 0 i
    simp only [ucol,ite_mul,one_mul,zero_mul,← Finset.sum_filter] at gg
    rw [show (Finset.univ.filter (· ∈ U))=U by ext; simp,sumU (n i)] at gg
    change (∑ j,n i (B j).1)=_
    rw [gg]
    fin_cases i <;> decide +kernel
  have dimB j : restrictedDimension d (B j).1=(sizes j:ℝ) := by
    have eq := (restrictedDimension_eq p (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) val (B j).1).symm.trans (sizesB j)
    exact_mod_cast eq
  have dimensions (j) : (∑ i,L j i*v i)=sizes j := by
    have hh := dimB j
    rw [restrictedDimension,← e.sum_comp] at hh
    simp only [d,Equiv.symm_apply_apply] at hh
    exact_mod_cast hh
  have actual := determine_rows L (fun j => by simp [L,ucol,(B j).2,U]) dimensions col
  have row (a j : Fin 4) : n a (B j).1=rows j a := congrFun (congrFun actual j) a
  let W (i : Fin 4) := ∑ b∈U, (n i b:ℝ)*restrictedDimension d b
  let Q (i j : Fin 4) := ∑ b∈Uᶜ, n i b*n j b
  have weight (i) : W i=∑ j,(rows j i:ℝ)*(sizes j:ℝ) := by
    change (∑ b∈U,(n i b:ℝ)*restrictedDimension d b)=_
    rw [sumU (fun b => (n i b:ℝ)*restrictedDimension d b)]
    simp only [row,dimB]
  have complement (i j) : (∑ l,rows l i*rows l j)+Q i j=∑ u,∑ w,t i u w*t u j w := by
    have eq := U.sum_add_sum_compl (fun b => n i b*n j b)
    rw [sumU (fun b => n i b*n j b),gram] at eq
    simpa only [row,Q] using eq
  have qgg := complement 1 1
  have qgi := complement 1 3
  norm_num [rows,t,fixedInvolutionTable,selfDualTable,Fin.sum_univ_four,Matrix.cons_val] at qgg qgi
  have wg := weight 1
  have wi := weight 3
  norm_num [rows,sizes,Fin.sum_univ_four,Matrix.cons_val] at wg wi
  have total : (∑ j,d j^2)=42 := by
    rw [←e.sum_comp,Fin.sum_univ_four];norm_num [d,v,Matrix.cons_val]
  have d1 : d (e 1)=1 := by norm_num [d,v,Matrix.cons_val]
  have d3 : d (e 3)=6 := by norm_num [d,v,Matrix.cons_val]
  have nu (i : Fin 4) (h : i≠0) : e i≠fusionUnitClass ℂ := hu ▸ e.injective.ne h
  have obstruct := involution_coupled_mass p hs (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) val pos (e 1) (e 3)
    (nu 1 (by decide)) (nu 3 (by decide)) (e.injective.ne (by decide)) d1 (sd (e 1))
  change Q 1 1=2 → (∑ j,d j^2)/2-W 1=1 → 0<W 1 → 2*W 3+(∑ j,d j^2)*(Q 1 3:ℝ)≤(∑ j,d j^2)*(d (e 3)+1) at obstruct
  rw [total,wg,wi,d3,show Q 1 1=2 by omega,show Q 1 3=3 by omega] at obstruct
  norm_num at obstruct

end CatLib.RankFour.FortyTwo

namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization

/-- Every integral complex fusion category with the self-dual fixed-action
table has the based Grothendieck ring of the dihedral group of order ten. -/
theorem fixed_integral_listed {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    {a b c d : ℕ} (ht : categoryTable ℂ e=fixedInvolutionTable a b c d)
    (hi : IsIntegralFusion (C:=C) ℂ) : Model.repD10.Represents C := by
  rcases fixed_integral_candidates sd e hu ht hi with listed | ⟨π,hπ⟩
  · exact listed
  exfalso
  obtain ⟨p,hs⟩ := spherical_of_weaklyIntegral sd (hi.isWeaklyIntegral ℂ)
  let u := e.symm (fusionUnitClass ℂ)
  have ux : u=0 := by simp [u,←hu]
  have pu : π 0=u := by
    by_contra bad
    have h := hπ 0 (π.symm u) (π.symm u)
    have left (j : Fin 4) : fixedInvolutionTable 1 0 2 5 0 j j=1 := by fin_cases j <;> rfl
    rw [left,π.apply_symm_apply] at h
    have right := (categoryTable_laws ℂ e).rightUnit (π 0) u
    change categoryTable ℂ e (π 0) u u=(if π 0=u then 1 else 0) at right
    simp [bad] at right
    omega
  exact FortyTwo.exclusion p hs sd (π.trans e) (by change e (π 0)=_;rw [pu];simp [u])
    (funext fun i => funext fun j => funext fun k => (hπ i j k).symm)

end CatLib.RankFour
