/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:40:13 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Sign
public import CatLib.FusionCategory.SuperWitt.MinimalExtension

/-! # Frobenius–Perron signatures of Witt and super-Witt classes -/

@[expose] public section
noncomputable section
namespace CatLib.Signature
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

attribute [local instance] centerRigid

theorem perron (C : Type*) [Category* C] [FusionCategory ℂ C] :
    Positive (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  let := SimpleClass.fintype ℂ C
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  intro σ
  let v (i : SimpleClass C) := σ (fusionFPDim ℂ i.rep : ℂ)
  have real (i) : ((v i).re : ℂ) = v i := by
    apply Complex.conj_eq_iff_re.mp
    unfold v
    rw [fusionFPDim_eq_basedRing]
    exact (fusionBasedRingData ℂ).fpDim_totallyReal (fusionBasedRingData_isFusion ℂ).2
      σ.toRatAlgEquiv _
  have ne (i) : (v i).re ≠ 0 := fun h => (map_ne_zero σ).mpr
    (Complex.ofReal_ne_zero.mpr (fusionFPDim_rep_pos ℂ i).ne') ((real i).symm.trans (by simp [h]))
  refine ⟨∑ i, (v i).re ^ 2, Finset.sum_pos (fun i _ => sq_pos_of_ne_zero (ne i))
    Finset.univ_nonempty, ?_⟩
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))]
  simp only [Equiv.refl_apply, Complex.ofReal_sum, Complex.ofReal_pow, map_sum, map_pow, real]
  rfl

abbrev Signs := Additive ℤˣ
variable {x y : ℂ} (σ : ℂ ≃+* ℂ)

/-- Pointwise signatures are written additively in the target. -/
def value (x : ℂ) : Signs := Additive.ofMul (sign σ x)

theorem Positive.add (h : Positive x) (g : Positive y) :
    value σ x + value σ y = value σ (x*y) :=
  congrArg Additive.ofMul (h.sign_mul σ g).symm

theorem Positive.zero (h : Positive x) : value σ (x^2) = 0 :=
  congrArg Additive.ofMul (h.sign_sq σ)

theorem relative {x y z : ℂ} (hx : Positive x) (hy : Positive y) (hz : Positive z)
    (e : x*y = z*2) :
    (value σ x + value σ 2) + (value σ y + value σ 2) = value σ z + value σ 2 := by
  have twozero : value σ 2 + value σ 2 = 0 := by
    rw [two.add σ two, ← pow_two, two.zero]
  have a : value σ x + value σ y = value σ z + value σ 2 := by
    rw [hx.add σ hy, hz.add σ two, e]
  rw [← a, add_add_add_comm, twozero, add_zero]

/-- The FP signature homomorphism on the ordinary Witt group. -/
def fp : WittGroup ℂ →+ Signs :=
  Witt.descend (fun X => value σ (fusionGlobalFPDim (C := X.C) ℂ)) {
    equiv := fun X Y e => by rw [fusionGlobalFPDim_equivalence ℂ e.equiv]
    add := fun X Y Z p => by
      rw [(perron X.C).add σ (perron Y.C), ← Complex.ofReal_mul, p.globalFPDim]
    zero := fun C _ _ => by
      let := fusionCategory_center ℂ C
      change value σ (fusionGlobalFPDim (C := Center C) ℂ) = 0
      rw [globalFPDim_center_of_fusion, Complex.ofReal_pow, (perron C).zero] }

@[simp] theorem fp_class (X : Witt.Model ℂ) :
    fp σ (Witt.classOf X) = value σ (fusionGlobalFPDim (C := X.C) ℂ) :=
  Witt.descend_classOf _ _ _

/-- Normalization by the signature of sVec makes relative products additive. -/
def superFP : SuperWittGroup ℂ →+ Signs :=
  SuperWitt.descend (fun X => value σ (fusionGlobalFPDim (C := X.C) ℂ) + value σ 2) {
    equiv := fun X Y e => by rw [fusionGlobalFPDim_equivalence ℂ e.equiv]
    add := fun X Y Z p => by
      let := SimpleClass.fintype ℂ Z.C
      apply relative σ (perron X.C) (perron Y.C) (perron Z.C)
      exact_mod_cast p.fpDim
    zero := fun C _ _ T => by
      rw [(perron T.center.C).add σ two, mul_comm, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_mul, T.center_fpDim, Complex.ofReal_pow, (perron C).zero] }

@[simp] theorem superFP_class (X : SuperWitt.Model ℂ) :
    superFP σ (SuperWitt.classOf X) = value σ (fusionGlobalFPDim (C := X.C) ℂ) + value σ 2 :=
  SuperWitt.descend_classOf _ _ _

theorem superFP_baseChange : (superFP σ).comp (SuperWitt.baseChange ℂ) = fp σ := by
  apply Witt.hom_ext
  intro X
  rw [AddMonoidHom.comp_apply, SuperWitt.baseChange_classOf, superFP_class, fp_class,
    Witt.Model.tensorSVec_fpDim, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ← (perron X.C).add σ two, add_assoc, two.add σ two, ← pow_two, two.zero, add_zero]

end CatLib.Signature
