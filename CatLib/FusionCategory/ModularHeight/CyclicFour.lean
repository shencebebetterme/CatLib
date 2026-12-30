/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:36:44 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.CyclicCharacter
public import CatLib.FusionCategory.ModularHeight.IsingPairMatch

/-! # The four labels for an arbitrary presentation of the cyclic category -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits FusionCenter TensorIdentityAut CyclicMetric
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3300
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4000
attribute [local instance] Abelian.hasFiniteBiproducts CyclicMetric.braidedFusion

def fourDegrees : Fin 4 ≃ G 1 where
  toFun i := label 1 i.val
  invFun a := ⟨rep 1 a, ZMod.val_lt a.toAdd⟩
  left_inv i := by
    apply Fin.ext
    simp only [label, one_mul, rep_degree, Nat.mod_eq_of_lt (show i.val < modulus 1 from i.isLt)]
  right_inv a := by simp [label]

theorem four_degree_order : orderOf (label 1 1 ^ 2) = 2 := by
  rw [← (localDegrees 1).orderOf_eq, map_pow]
  change orderOf ((generator 1 ^ rep 1 (label 1 1)) ^ 2) = 2
  rw [label, one_mul, rep_degree_one, pow_one, secondOrder]

theorem four_phase (i : Fin 4) : ((form 1).q (label 1 i.val) : ℂ) = (fourTwist i)⁻¹ := by
  rw [twist_label, inv_pow]
  congr 1
  fin_cases i
  · exact pow_zero _
  · exact pow_one _
  · exact fourth_twist
  · change (Ising.ζ ^ 2) ^ 9 = Ising.ζ ^ 2
    rw [show 9 = 4+4+1 from rfl, pow_succ, pow_add, fourth_twist]
    ring

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]

theorem four_pointed (E : LinearBraidedEquivalence ℂ C (Ambient 1)) :
    IsPointedTensorCategory (C := C) := by
  intro V h
  let := simple_obj E.equiv.functor V
  have a := pointed 1 (E.equiv.functor.obj V) inferInstance
  exact (a.map E.symm.equiv.functor).of_iso (E.equiv.unitIso.app V).symm

/-- The inverse of a braided identification with the cyclic model
determines a labelling by the powers of a generator. -/
theorem four_negative_labels (E : LinearBraidedEquivalence ℂ C (Ambient 1))
    {r : RibbonStructure C} (hr : PositiveRibbon r) :
    ∃ (e : Fin 4 ≃ SimpleClass C) (w : (Skeleton C)ˣ),
      e 0 = fusionUnitClass ℂ ∧ w.val = toSkeleton (e 2).rep ∧ orderOf w = 2 ∧
      (∀ i, ((monodromyHom C w).simpleScalar ℂ (e i) : ℂ) = (-1 : ℂ)^i.val) ∧
      (∀ i, r.θ.hom.app (e i).rep = (fourTwist i)⁻¹ • 𝟙 (e i).rep) := by
  have pt := four_pointed E
  let := PointedFusionCategory.ofExisting ℂ C pt
  let := PointedBraiding.finiteUnits ℂ C
  let := FusionCategory.simpleUnit (C := C) ℂ
  obtain ⟨f,q⟩ := PointedBraiding.fusionForm_of_presentation (cocycle 1) E.symm
  let g := f (label 1 1)
  let u := simpleClassEquivTensorUnits pt
  let e := (fourDegrees.trans f.toEquiv).trans u.symm
  have eq (i : Fin 4) : g^i.val = f (label 1 i.val) := by
    dsimp [g]
    rw [← map_pow, label_pow, one_mul]
  have v (i : Fin 4) : (g^i.val).val = toSkeleton (e i).rep := by
    rw [eq, ← simpleClassEquivTensorUnits_val pt]
    change _ = Units.val (u (u.symm (f (label 1 i.val))))
    rw [Equiv.apply_symm_apply]
  have sc (i : Fin 4) :
      (PointedBraiding.self (hasScalarEnd_unit ℂ (C := C)) (g ^ i.val) : ℂ) = (fourTwist i)⁻¹ := by
    rw [eq]
    exact (congrArg Units.val (q _).symm).trans (four_phase i)
  refine ⟨e, g^2, ?_, v 2, ?_, ?_, ?_⟩
  · apply u.injective
    apply Units.ext
    change toSkeleton (e 0).rep = toSkeleton (fusionUnitClass ℂ (C := C)).rep
    rw [← v 0, show (0 : Fin 4).val = 0 from rfl, pow_zero, Units.val_one, Skeleton.one_eq]
    exact toSkeleton_eq_toSkeleton_iff.mpr ⟨(fusionUnitClassRepIso ℂ).symm⟩
  · exact (show orderOf (g^2) = orderOf (label 1 1 ^ 2) by
      dsimp [g]; rw [← map_pow, MulEquiv.orderOf_eq]).trans four_degree_order
  · intro i
    have t : (PointedBraiding.self (hasScalarEnd_unit ℂ (C := C)) g : ℂ) = (Ising.ζ ^ 2)⁻¹ := by
      have h := sc 1
      rw [show (1 : Fin 4).val = 1 from rfl, pow_one] at h
      exact h
    rw [simpleScalar_eq_monodromy _ _ _ (v i), power_monodromy,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, t, inv_pow, fourth_twist,
      inv_neg, inv_one]
  · intro i
    let j := e i
    let a : j.rep ≅ PointedBraiding.rep (g^i.val) :=
      (fromSkeletonToSkeletonIso _).symm ≪≫ (fromSkeleton C).mapIso (eqToIso (v i).symm)
    let h := pt j.rep inferInstance
    let := (h.tensor h).simple
    have t := PointedBraiding.self_spec_of_iso (hasScalarEnd_unit ℂ (C := C)) a
    rw [sc, hr.self_braiding_eq_twist j (fusionFPDim_rep_of_invertible ℂ j h)] at t
    have d := smul_left_injective ℂ (id_nonzero (j.rep ⊗ j.rep)) t
    exact (twistScalar_smul_id ℂ r j).symm.trans (by rw [d])

end CatLib.ModularHeight
