/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:36:22 +08:00
-/
module

public import CatLib.FusionCategory.Grading.EvenSimple
public import CatLib.NumberTheory.PrimePowerRootSum
public import CatLib.FusionCategory.Witt.WeakReduction
public import CatLib.FusionCategory.Witt.DimensionFour
public import CatLib.FusionCategory.Core.MarkedScalars
public import CatLib.GroupTheory.AbelianTraceCyclic
public import CatLib.Models.GradedVec.Twist.Dimension

/-! # Prime-power twists and anisotropic pointed categories -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false

variable {X : Model ℂ} [Fintype (SimpleClass X.C)] {r : RibbonStructure X.C}
open AbelianThreeCocycle

omit [Fintype (SimpleClass X.C)] in
/-- The diagonal quadratic form bounds the twist order by the square of the rank. -/
theorem pointed_twist_power (pt : IsPointedTensorCategory (C := X.C)) (hr : PositiveRibbon r)
    {N : ℕ} (dim : fusionGlobalFPDim (C := X.C) ℂ = N) (i : SimpleClass X.C) :
    twistScalar ℂ r i ^ (N*N) = 1 := by
  let := PointedFusionCategory.ofExisting ℂ X.C pt
  obtain ⟨G,gp,fin,v,⟨E⟩⟩ := PointedFusionCategory.exists_braidedGradedEquivalence ℂ X.C
  let := Fintype.ofFinite G
  let := GradedVec.twistedBraiding v.property
  let q := diagonal G ℂˣ v
  let Y (x : G) : X.C := E.equiv.functor.obj (GradedVec.line ℂ x)
  let M : Marking q.val Y := ⟨v,fun _ => rfl,E,fun _ => ⟨Iso.refl _⟩⟩
  obtain ⟨x,⟨e⟩⟩ := M.cover i.rep inferInstance
  let := FusionCategory.simpleUnit (C := X.C) ℂ
  let a := pt i.rep inferInstance
  let := (a.tensor a).simple
  have sc : twistScalar ℂ r i = (q.val x : ℂ) :=
    smul_left_injective ℂ (id_nonzero _) ((hr.self_braiding_eq_twist i
      (fusionFPDim_rep_of_invertible ℂ i a)).symm.trans (PointedBraiding.self_iso e.symm (M.self x)))
  have card : Fintype.card G = N := Nat.cast_injective (R := ℝ) <|
    (TwistedGradedVec.globalFPDim (assoc v)).symm.trans
      ((fusionGlobalFPDim_equivalence ℂ E.equiv).trans dim)
  rw [sc,← Units.val_pow_eq_pow_val,← quadratic_pow,← card,pow_card_eq_one,quadratic_one]
  rfl

/-- A completely anisotropic category has no nontrivial invertible
simple with canonical twist one. -/
theorem anisotropic_boson (an : IsCompletelyAnisotropic ℂ X.C) (hr : PositiveRibbon r)
    (i : SimpleClass X.C) (a : IsTensorInvertible i.rep) (t : twistScalar ℂ r i = 1) :
    i = fusionUnitClass ℂ := by
  have d := fusionFPDim_rep_of_invertible ℂ i a
  have c : Centralizes i.rep i.rep := by
    change (β_ i.rep i.rep).hom ≫ (β_ i.rep i.rep).hom = 𝟙 _
    rw [hr.self_braiding_eq_twist i d,t,one_smul,Category.id_comp]
  have dim := hr i
  rw [d,Complex.ofReal_one] at dim
  change quantumDimension ℂ (r.θ.hom.app i.rep ≫ (drinfeldIso i.rep).hom) = _ at dim
  rw [← twistScalar_smul_id ℂ r i,t,one_smul] at dim
  erw [Category.id_comp] at dim
  obtain ⟨E,tan,m⟩ := ClosedSimpleClasses.exists_tannakian_of_self (k := ℂ) i c
    ⟨1,by rw [Nat.cast_one]; exact dim⟩
  rw [trivial_tannakian (X := X) an tan,ClosedSimpleClasses.bottom_eq_trivial] at m
  exact m


/-- In square prime-power dimension the canonical Gauss sum with charge
one is a positive integer. Removing the unit leaves a strictly positive
integer unless the whole category is trivial. -/
theorem anisotropic_pointed_charge_one (an : IsCompletelyAnisotropic ℂ X.C)
    (pt : IsPointedTensorCategory (C := X.C)) (hr : PositiveRibbon r)
    (charge : multiplicativeCentralCharge r = 1) {p n : ℕ} (hp : p.Prime)
    (d : fusionGlobalFPDim (C := X.C) ℂ = ((p^(n*2) : ℕ) : ℝ)) : classOf X = 0 := by
  by_cases z : n = 0
  · exact zero_of_units X ((fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits ℂ).mp (by simpa [z] using d))
  let m := p^n
  have large : 1 < m := Nat.one_lt_pow z hp.one_lt
  have gauss : ∑ i : SimpleClass X.C, twistScalar ℂ r i = (m : ℂ) := by
    rw [multiplicativeCentralCharge_eq r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)] at charge
    have dim : (∑ i : SimpleClass X.C, fusionFPDim ℂ i.rep ^ 2) = (m : ℝ)^2 := by
      rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass X.C)),pow_mul,Nat.cast_pow] at d
      exact d
    unfold PositiveRibbon at hr
    simp only [hr,Complex.norm_real,Real.norm_eq_abs,sq_abs,dim,
      Real.sqrt_sq (Nat.cast_nonneg m),Complex.ofReal_natCast] at charge
    have a := (div_eq_one_iff_eq (by exact_mod_cast (show m ≠ 0 by omega) : (m : ℂ) ≠ 0)).mp charge
    simpa [fun i : SimpleClass X.C => fusionFPDim_rep_of_invertible ℂ i (pt _ inferInstance)] using a
  let u := fusionUnitClass (C := X.C) ℂ
  let s := Finset.univ.erase u
  have sum : ∑ i ∈ s, twistScalar ℂ r i = ((m-1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub large.le,Nat.cast_one]
    apply eq_sub_of_add_eq
    have e := Finset.sum_erase_add _ (twistScalar ℂ r) (Finset.mem_univ u)
    rw [gauss,show twistScalar ℂ r u = 1 from twistScalar_vacuum r] at e
    exact e
  have roots (i : SimpleClass X.C) (_ : i ∈ s) : twistScalar ℂ r i ^ (p^(n*2+n*2)) = 1 := by
    rw [pow_add]
    exact pointed_twist_power (X := X) pt hr d i
  obtain ⟨i,hi,t⟩ := CyclotomicProjection.exists_one hp s _ roots (by omega) sum
  exact ((Finset.mem_erase.mp hi).1 (anisotropic_boson (X := X) an hr i (pt _ inferInstance) t)).elim

end CatLib.Witt
