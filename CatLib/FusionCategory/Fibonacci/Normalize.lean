/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:54:58 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Equations
public import CatLib.FusionCategory.GoodReduction.Dimension
public import CatLib.TensorCategory.Pivotal.PairingNorm
public import CatLib.FusionCategory.FibonacciAction

/-! # Positive Fibonacci recoupling

The cup coefficient satisfies both the pentagon quadratic and a
squared-norm identity. These determine the positive root even though
the original inclusion and projection were arbitrary. One change of
scale on the unit summand then normalizes both trivalent trees.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
open Limits FusionCenter

namespace Split
variable {A : C} [Simple A] (S : Split A)
attribute [local instance] simpleOne

def selfDual (S : Split A) : (Aᘁ : C) ≅ A := by
  let := simple_rightDual ℂ A
  let u := ρ_ (Aᘁ : C)
  let adj := tensorLeftHomLinearEquiv ℂ (𝟙_ C) A (Aᘁ) A
  let w : (Aᘁ : C) ⟶ A := u.inv ≫ adj.symm S.cup
  have wn : w ≠ 0 := by
    intro z
    have h : S.cup ≠ 0 := fun e => id_nonzero (𝟙_ C) (by simpa [e] using S.cup_cap.symm)
    apply (map_ne_zero_iff _ adj.symm.injective).mpr h
    simpa [w] using congrArg (fun f => u.hom ≫ f) z
  let : IsIso w := isIso_of_hom_simple wn
  exact asIso w

namespace MatrixData
variable {S} (D : MatrixData S)

theorem closure (dim : fusionFPDim ℂ A = φ) (p : ExactPairing A A) :
    pairingTrace ℂ p p * D.a = 1 := by
  obtain ⟨s,hs⟩ := S.cup_span dim p.coevaluation'
  obtain ⟨t,ht⟩ := S.cap_span dim p.evaluation'
  have h : pairingTrace ℂ p p = s * t := by
    rw [pairingTrace_eq_iff,hs,ht,Linear.smul_comp,Linear.comp_smul,S.cup_cap,smul_smul]
  have r : S.r ≫ S.proj = D.a • 𝟙 A := by
    rw [D.move,Preadditive.add_comp,Linear.smul_comp,Linear.smul_comp,
      S.l_proj,S.ll_proj,smul_zero,add_zero]
  have e := (ρ_ A).inv ≫= p.coevaluation_evaluation' =≫ (λ_ A).hom
  rw [hs,ht,MonoidalLinear.whiskerLeft_smul,MonoidalLinear.smul_whiskerRight] at e
  simp only [Category.assoc,Linear.smul_comp,Linear.comp_smul,
    Iso.inv_hom_id,Category.comp_id] at e
  simp only [Split.r,proj,Category.assoc] at r
  rw [r,smul_smul,smul_smul] at e
  rw [h,mul_comm s t]
  exact smul_left_injective ℂ (id_nonzero A) (e.trans (one_smul ℂ _).symm)

theorem positive (pu : IsPseudoUnitary C) (dim : fusionFPDim ℂ A = φ) :
    D.a = alpha := by
  let p : ExactPairing A A := exactPairingCongrRight S.selfDual.symm
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  obtain ⟨q,_⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary pu
  have sq := (pairingNorm_eq ℂ p p (q.iso.app A)).trans (squaredNorm_eq_fpDim_sq pu _)
  rw [dim,pairingNorm,← pow_two] at sq
  have e := congrArg (· ^ 2) (D.closure dim p)
  rw [mul_pow,sq,one_pow] at e
  have f : (φ : ℂ)^2 = (φ : ℂ) + 1 := by exact_mod_cast Real.goldenRatio_sq
  have g := D.solve.2.2.2.1
  have ne : (φ : ℂ)^2 ≠ 0 := by exact pow_ne_zero _ (by exact_mod_cast Real.goldenRatio_pos.ne')
  apply mul_left_cancel₀ ne
  unfold alpha
  linear_combination (φ : ℂ)^2 * g - e - ((φ : ℂ) - 1) * f

def normalize (pu : IsPseudoUnitary C) (dim : fusionFPDim ℂ A = φ) : Local A where
  cup := D.c • S.cup
  cap := D.c⁻¹ • S.cap
  tr := S.tr
  mul := S.mul
  cup_cap := by simp [Linear.smul_comp,Linear.comp_smul,smul_smul,D.solve.2.2.2.2,S.cup_cap]
  tr_mul := S.tr_mul
  cup_mul := by simp [Linear.smul_comp,S.cup_mul]
  tr_cap := by simp [Linear.comp_smul,S.tr_cap]
  total := by simp [Linear.smul_comp,Linear.comp_smul,smul_smul,D.solve.2.2.2.2,S.total]
  unit := by rw [Linear.smul_comp,D.unit,D.solve.1,one_smul,Linear.smul_comp]
  move := by
    rw [MonoidalLinear.whiskerLeft_smul,MonoidalLinear.smul_whiskerRight,Linear.smul_comp,
      Linear.comp_smul,Linear.comp_smul]
    change D.c • S.r = alpha • (D.c • S.l) + alpha • S.ll
    rw [D.move,smul_add,smul_smul,smul_smul,smul_smul,mul_comm D.c D.a,mul_comm D.c D.b,
      D.solve.2.2.1,D.positive pu dim]
  stay := by
    rw [MonoidalLinear.smul_whiskerRight,Linear.comp_smul]
    change S.rr = D.c • S.l + (-alpha) • S.ll
    rw [D.stay,D.solve.2.1,D.positive pu dim]

end MatrixData
end Split

/-- A Fibonacci square in a pseudo-unitary fusion category admits the
descent-scaled recoupling matrices. -/
theorem local_of_square (pu : IsPseudoUnitary C) (A : C) [Simple A]
    (dim : fusionFPDim ℂ A = φ) (e : A ⊗ A ≅ (𝟙_ C) ⊞ A) : Nonempty (Local A) := by
  obtain ⟨D⟩ := (Split.ofIso e).data dim
  exact ⟨D.normalize pu dim⟩

end CatLib.Fibonacci
