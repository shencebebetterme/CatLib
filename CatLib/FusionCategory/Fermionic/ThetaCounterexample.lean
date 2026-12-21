/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:07:59 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.BinaryTwist

/-! # A rank-four theta action extending to PSL₂(ℤ) -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

open scoped MatrixGroups
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The final clause of Theorem 2.7 of arXiv:1603.09294v3 fails even
for a unitary modular closure. Take two copies of the charge-one closure
of sVec and the fermion in the second factor. The neutral sector has
eight invertible simples. Its four orbits have trivial squared twist. -/
theorem theta_counterexample :
    ∃ (B : SuperWitt.Model ℂ) (_c : CStarCategory B.C) (_u : UnitaryMonoidalCategory B.C)
      (Z : Witt.Model ℂ) (_n : Fintype (SimpleClass B.C)) (r : RibbonStructure B.C) (P : Sector r),
      UnitaryExtends B Z ∧ Fintype.card P.Label = 4 ∧ P.squaredTwist = 1 ∧
      ∃ ρ : PSL(2,ℤ) →* GL P.Label ℂ,
        (ρ (ThetaGroup.project ModularGroup.S)).val = P.normalized ∧
        (ρ (ThetaGroup.project (ModularGroup.T ^ 2))).val = P.squaredTwist := by
  obtain ⟨A,c,u,⟨e⟩,_,U,t,_⟩ := sVec_sixteen
  let X := U 0
  have x : FermionicFour X 1 := by simpa [X] using (t 0).2
  obtain ⟨⟨j,_⟩,a,p⟩ := unitary_iff.mp (t 0).1
  let b : LinearBraidedEmbedding ℂ (SVec ℂ) A.C :=
    { F := e.equiv.functor, ff := e.equiv.fullyFaithfulFunctor }
  let := X.tensorSVec.fusion
  let Z := X.tensor X
  let := Z.fusion
  let q := X.tensorProduct X
  have y : Extends X.tensorSVec Z :=
    product_closure (B := X.tensorSVec) (D := X) (E := X) .refl (b.trans j) x.dim
  obtain ⟨B,ca,ua,⟨E⟩,v⟩ := y.unitary_base (a.tensor a) (q.pseudoUnitary p p)
  have d : fusionGlobalFPDim (C := B.C) ℂ = 8 := by
    rw [← fusionGlobalFPDim_equivalence ℂ E.equiv,X.tensorSVec_fpDim,x.dim]
    norm_num
  let n := SimpleClass.fintype ℂ B.C
  have pu : IsPseudoUnitary B.C := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
    ⟨8,by norm_num; exact d⟩
  obtain ⟨r,hr⟩ := pseudoUnitary_iff_positiveRibbon.mp pu
  let := SimpleClass.fintype ℂ Z.C
  let P := ofSuperCenter B.base hr
  refine ⟨B,ca,ua,Z,n,r,P,v,?_⟩
  obtain ⟨cz,uz,s,i,hs,hm,_⟩ := v
  have all := binary_square x q hs.positive
  have pt := pointed_of_twist_square hs.positive hm all
  have info (l : SimpleClass B.C) : twistScalar ℂ r l ^ 2 = 1 ∧ fusionFPDim ℂ l.rep = 1 := by
    obtain ⟨k,k₁,k₂⟩ := inclusion_data i hr hs.positive l
    exact ⟨by rw [k₁,all],k₂.trans (fusionFPDim_rep_of_invertible ℂ k (pt _ inferInstance))⟩
  have h (l : SimpleClass B.C) := (info l).1
  refine ⟨?_,by simp [Sector.squaredTwist,h],P.extends_psl h⟩
  have rank : Fintype.card (SimpleClass B.C) = 8 := by
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass B.C))] at d
    simp only [Equiv.refl_apply,fun l => (info l).2,one_pow,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one] at d
    exact_mod_cast d
  rw [← Fintype.card_congr P.labels,Fintype.card_prod,Fintype.card_bool] at rank
  omega

end CatLib.Fermionic
