/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:39:31 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PrimePowerDouble
public import CatLib.FusionCategory.Signature.WittCharge
public import CatLib.NumberTheory.TorsionParity

/-! # The charge of a pointed category of odd square dimension -/

@[expose] public section
noncomputable section
namespace CatLib.Signature.Pointed
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false

variable {X : Model ℂ} [Fintype (SimpleClass X.C)] {r : RibbonStructure X.C}
open AbelianThreeCocycle

theorem gauss (pt : IsPointedTensorCategory (C := X.C)) (hr : PositiveRibbon r)
    {d : ℕ} (dim : fusionGlobalFPDim (C := X.C) ℂ = (d:ℝ)^2) :
    ∑ i : SimpleClass X.C, twistScalar ℂ r i = d * multiplicativeCentralCharge r := by
  have dm : (∑ i : SimpleClass X.C, fusionFPDim ℂ i.rep ^ 2) = (d : ℝ)^2 := by
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass X.C))] at dim
    exact dim
  have nz : (d : ℂ) ≠ 0 := by
    have q : 0 < (d:ℝ)^2 := dm ▸ Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨fusionUnitClass ℂ,Finset.mem_univ _,sq_pos_of_pos (fusionFPDim_rep_pos ℂ _)⟩
    exact_mod_cast (show d ≠ 0 by intro e; simp [e] at q)
  rw [multiplicativeCentralCharge_eq r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)]
  unfold PositiveRibbon at hr
  simp only [hr,Complex.norm_real,Real.norm_eq_abs,sq_abs,dm,
    Real.sqrt_sq (Nat.cast_nonneg d),Complex.ofReal_natCast,mul_div_cancel₀ _ nz]
  simp [fun i : SimpleClass X.C => fusionFPDim_rep_of_invertible ℂ i (pt _ inferInstance)]

theorem marked_gauss (pt : IsPointedTensorCategory (C := X.C)) (hr : PositiveRibbon r)
    {d : ℕ} (dim : fusionGlobalFPDim (C := X.C) ℂ = (d:ℝ)^2)
    {G : Type} [CommGroup G] [Fintype G]
    {q : quadraticForms G ℂˣ} {Y : G → X.C} (M : letI := PointedFusionCategory.ofExisting ℂ X.C pt; Marking q.val Y) :
    ∑ i, (q.val i : ℂ) = d * multiplicativeCentralCharge r := by
  let := PointedFusionCategory.ofExisting ℂ X.C pt
  let s (i : G) := M.simple i
  let f (i : G) := @SimpleClass.of _ _ _ (Y i) (s i)
  have inj : Function.Injective f := fun _ _ e => M.unique (SimpleClass.of_eq_iff.mp e).some
  have surj : Function.Surjective f := by
    intro i
    obtain ⟨a,t⟩ := M.cover i.rep inferInstance
    exact ⟨a,(SimpleClass.of_eq_iff.mpr t).trans (SimpleClass.of_rep i)⟩
  rw [← gauss (X:=X) pt hr dim,← Equiv.sum_comp (Equiv.ofBijective f ⟨inj,surj⟩)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let j := f i
  have e : Y i ≅ j.rep := (SimpleClass.of_eq_iff.mp (SimpleClass.of_rep j).symm).some
  let := FusionCategory.simpleUnit (C:=X.C) ℂ
  let a := pt j.rep inferInstance
  let := (a.tensor a).simple
  change _ = twistScalar ℂ r j
  exact (smul_left_injective ℂ (id_nonzero _) ((hr.self_braiding_eq_twist j
    (fusionFPDim_rep_of_invertible ℂ j a)).symm.trans (PointedBraiding.self_iso e.symm (M.self i)))).symm

theorem odd_charge (pt : IsPointedTensorCategory (C := X.C)) (hr : PositiveRibbon r)
    {d : ℕ} (hd : Odd d) (dim : fusionGlobalFPDim (C := X.C) ℂ = (d:ℝ)^2) :
    multiplicativeCentralCharge r ^ 2 = 1 := by
  let := PointedFusionCategory.ofExisting ℂ X.C pt
  obtain ⟨G,gp,fin,v,⟨E⟩⟩ := PointedFusionCategory.exists_braidedGradedEquivalence ℂ X.C
  let := Fintype.ofFinite G
  let := GradedVec.twistedBraiding v.property
  let q := diagonal G ℂˣ v
  let Y (x : G) : X.C := E.equiv.functor.obj (GradedVec.line ℂ x)
  let M : Marking q.val Y := ⟨v,fun _ => rfl,E,fun _ => ⟨Iso.refl _⟩⟩
  have card : Fintype.card G = d^2 := Nat.cast_injective (R := ℝ) <|
    (TwistedGradedVec.globalFPDim (assoc v)).symm.trans
      ((fusionGlobalFPDim_equivalence ℂ E.equiv).trans (dim.trans (Nat.cast_pow _ _).symm))
  have odd : Odd (Fintype.card G) := by rw [card]; exact hd.pow
  refine TorsionParity.sign odd (fun i => (q.val i : ℂ)) (by rw [quadratic_one]; rfl)
    (fun i => by rw [q.property.1 i]) (fun i => ?_) hd
    (centralCharge_torsion r (r.isModular_iff_isMugerNondegenerate.mpr X.nd))
    (marked_gauss (X:=X) pt hr dim M)
  apply IsIntegral.of_pow (Nat.mul_pos (Fintype.card_pos (α:=G)) (Fintype.card_pos (α:=G)))
  rw [← Units.val_pow_eq_pow_val,← quadratic_pow,pow_card_eq_one,quadratic_one,Units.val_one]
  exact isIntegral_one

end CatLib.Signature.Pointed
