/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:57:28 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicCycle
public import CatLib.FusionCategory.SmallGlobal.Nine
public import CatLib.FusionCategory.Grading.ModularGenerator
public import CatLib.Modular.GaloisPermutation
public import CatLib.Modular.MugerCriterion

/-! # The signed Galois symmetry and the Perron column in dimension nine -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "f" => (fun i : SimpleClass C => fusionFPDim ℂ (SimpleClass.rep i))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)

structure Frame (r : RibbonStructure C) where
  modular : r.IsModular ℂ
  size : Fintype.card (SimpleClass C) = 6
  dim : (∑ i, ribbonSimpleDimension r i ^ 2) = 9
  self : ∀ i : SimpleClass C, fusionDualClass ℂ i = i
  b : SimpleClass C
  fp : ∀ i, r.sMatrix ℂ i b = f i * ribbonSimpleDimension r b
  σ : ℂ ≃ₐ[ℚ] ℂ
  π : Equiv.Perm (SimpleClass C)
  ε : SimpleClass C → ℂ
  sign : ∀ i, ε i = 1 ∨ ε i = -1
  move : ∀ i j, σ (r.sMatrix ℂ i j) = ε i * r.sMatrix ℂ (π i) j
  orbit : σ (ribbonSimpleDimension r b ^ 2) ≠ ribbonSimpleDimension r b ^ 2
  orbit₂ : σ (σ (ribbonSimpleDimension r b ^ 2)) ≠ ribbonSimpleDimension r b ^ 2
  cycle : σ (σ (σ (ribbonSimpleDimension r b))) = ribbonSimpleDimension r b
  trace : ∀ n : ℕ, ∃ m : ℤ, ribbonSimpleDimension r b ^ n + σ (ribbonSimpleDimension r b) ^ n +
    σ (σ (ribbonSimpleDimension r b)) ^ n = 3 * m

theorem orthogonal (hm : r.IsModular ℂ) (dim : (∑ i, d i ^ 2) = 9)
    (sd : ∀ i : SimpleClass C, fusionDualClass ℂ i = i) (i j : L) :
    ∑ a, S i a * S j a = if i = j then 9 else 0 := by
  have h := sMatrix_orthogonality_over ℂ r hm i j
  rw [sd] at h
  rw [← dim]
  exact h

theorem exists_frame (dim : (∑ i, d i ^ 2) = 9) (np : ¬ IsPointedTensorCategory (C := C)) :
    Nonempty (Frame r) := by
  let p := r.toBraidingTwist.toPivotal
  obtain ⟨nw,nd,size,sd,_⟩ := (nine p r.isSpherical dim).resolve_left np
  have hm := r.isModular_of_isMugerNondegenerate ℂ nd
  obtain ⟨b,hb⟩ := (all_characters_modular r hm).surjective
    (Complex.ofRealHom.comp (fusionFPCharacter (C:=C) ℂ))
  have fp (i : L) : S i b = f i * d b := by
    have eq := DFunLike.congr_fun hb (GrothendieckRing.of i.rep)
    rw [hopfLinkCharacter_simple,ribbonTrace_id_eq_ribbonSimpleDimension,
      div_eq_iff (ribbonSimpleDimension_ne_zero r _),RingHom.comp_apply,fusionFPCharacter_of] at eq
    rw [sMatrix_swap]
    exact eq
  have sq : F * d b ^ 2 = 9 := by
    have h := orthogonal hm dim sd b b
    simp only [r.sMatrix_comm ℂ b,← pow_two,fp,mul_pow,← Finset.sum_mul] at h
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C)),Complex.ofReal_sum]
    simp only [Equiv.refl_apply,Complex.ofReal_pow]
    exact h
  obtain ⟨σ,ne,ne₂,cube,tr⟩ := nine_cycle p r.isSpherical dim nw
  obtain ⟨π,ε,sign,move⟩ := ribbon_galois_signed_permutation ℂ r hm
    (δ := 3) (by rw [show (∑ i, ribbonSimpleDimensionOver ℂ r i ^ 2) = 9 from dim]; norm_num)
    σ.toRingEquiv
  have moved (τ : ℂ ≃ₐ[ℚ] ℂ) (h : τ F ≠ F) : τ (d b ^ 2) ≠ d b ^ 2 := by
    intro fix
    have e := congrArg τ sq
    rw [map_mul,fix,map_ofNat] at e
    exact h (mul_right_cancel₀ (pow_ne_zero _ (ribbonSimpleDimension_ne_zero r _)) (e.trans sq.symm))
  refine ⟨⟨hm,size,dim,sd,b,fp,σ,π,ε,sign,?_,moved σ ne,moved (σ*σ) ne₂,
    cube _ (mem p b),?_⟩⟩
  · intro i j
    have e : σ (S j i / 3) = ε i * (S j (π i) / 3) := move i j
    rw [map_div₀,map_ofNat,← mul_div_assoc] at e
    rw [sMatrix_swap r i,sMatrix_swap r (π i)]
    exact (div_left_inj' (by norm_num : (3:ℂ) ≠ 0)).mp e
  intro n
  obtain ⟨m,e⟩ := tr _ (pow_mem (mem p b) n) ((pivotalDimension_isIntegral ℂ p b.rep).pow n)
  simp only [map_pow] at e
  exact ⟨m,e⟩

end CatLib.SmallGlobal.Cubic
