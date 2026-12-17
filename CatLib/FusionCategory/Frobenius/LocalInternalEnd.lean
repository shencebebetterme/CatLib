/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:22:57 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.DualAction
public import CatLib.TensorCategory.Module.FusionInternalHom
public import CatLib.FusionCategory.Frobenius.StrongFrobenius

/-! # Internal Homs and the normalized dimension of a module object

Equation (9.1) of Burciu–Palcoux v2, including the off-diagonal entries.
For fixed J the internal Hom functor out of J scales the dimension vector.
Summing its multiplicities against the same vector determines the scale.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {C M : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ Y : M, IsFiniteSemisimple Y)
    (norm : (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ)

omit [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)] in
include ss in
/-- Evaluate an additive function by the multiplicities of simple quotients.
This applies in particular to Hom dimensions after restriction of scalars. -/
theorem sum_of_additive [LocallyFinite ℂ M]
    (add : ∀ {X : M} {n : ℕ} {V : Fin n → M}, (X ≅ ⨁ V) → d X = ∑ j, d (V j)) (Y : M) :
    (∑ i : SimpleClass M, (Module.finrank ℂ (Y ⟶ i.rep) : ℝ) * d i.rep) = d Y := by
  obtain ⟨n,v,⟨e⟩⟩ := (ss Y).exists_rep_decomposition
  rw [add e]
  have h (i : SimpleClass M) : Module.finrank ℂ (Y ⟶ i.rep) =
      ∑ j, if v j = i then 1 else 0 := by
    rw [((Linear.homCongr ℂ e (Iso.refl _)).trans (homFromBiproductLinearEquiv ℂ _ _)).finrank_eq,
      Module.finrank_pi_fintype]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · rw [h,finrank_endomorphism_simple_eq_one]
    exact finrank_hom_simple_simple_eq_zero_of_not_iso ℂ fun a =>
      h (by simpa using SimpleClass.of_eq_iff.mpr ⟨a⟩)
  simp_rw [h,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

omit [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)] in
include hd ss in
theorem dim_sum (Y : M) :
    (∑ i : SimpleClass M, (Module.finrank ℂ (Y ⟶ i.rep) : ℝ) * d i.rep) = d Y :=
  sum_of_additive ss hd.sum Y

variable {J : M} {H : M → C} (a : ∀ Y, ModuleInternalHom C J Y (H Y))

omit [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)] in
include hd ss a in
theorem hom_sum :
    (∑ i : SimpleClass M, fusionFPDim ℂ (H i.rep) * d i.rep) =
      fusionGlobalFPDim (C := C) ℂ * d J := by
  let := SimpleClass.fintype ℂ C
  let : (actionRight C J).Additive := Functor.additive_of_preserves_binary_products _
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C)),Finset.sum_mul]
  conv_lhs =>
    enter [2,i]
    rw [fusionFPDim_sum_simples,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  calc
    _ = fusionFPDim ℂ U.rep *
        ∑ i : SimpleClass M, (Module.finrank ℂ (U.rep ⊙ₗ J ⟶ i.rep) : ℝ) * d i.rep := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(ModuleInternalHom.actingHomLinearEquiv ℂ (a i.rep) U.rep).finrank_eq]
      ring
    _ = _ := by rw [dim_sum hd ss,hd.action,pow_two,mul_assoc]; rfl

omit [FiniteAbelianCategory ℂ M] in
include hd irr ss norm a in
theorem internalHom_fpDim (Y : M) : fusionFPDim ℂ (H Y) = d J * d Y := by
  have h : IsModuleFPDimension (C := C) ℂ (fun Z => fusionFPDim ℂ (H Z) + d Z) := {
    simple_pos i := by
      apply add_pos_of_nonneg_of_pos _ (hd.simple_pos i)
      let := SimpleClass.fintype ℂ C
      rw [fusionFPDim_sum_simples]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos ℂ j).le
    sum e := by
      rw [hd.sum e,Finset.sum_add_distrib]
      exact congrArg (· + _) (fusionFPDim_of_decomposition ℂ
        ((ModuleInternalHom.functor a).mapIso e ≪≫ (ModuleInternalHom.functor a).mapBiproduct _))
    action X Z := by
      rw [hd.action,mul_add,fusionFPDim_iso ℂ (ModuleInternalHom.lineator a X Z).symm,
        fusionFPDim_tensor] }
  obtain ⟨c,_,hc⟩ := hd.proportional h irr ss
  have eq (Z : M) : fusionFPDim ℂ (H Z) = (c-1)*d Z := by linarith [hc Z]
  have e := hom_sum hd ss a
  simp_rw [eq,mul_assoc,← pow_two,← Finset.mul_sum,norm] at e
  have nz : fusionGlobalFPDim (C := C) ℂ ≠ 0 := by
    rw [← norm]
    exact (Finset.sum_pos (fun i _ => sq_pos_of_pos (hd.simple_pos i)) Finset.univ_nonempty).ne'
  rw [eq,mul_right_cancel₀ nz (e.trans (mul_comm _ _))]

omit [FiniteAbelianCategory ℂ M] in
include hd irr ss norm in
theorem internalEnd_fpDim {D : C} (h : ModuleInternalHom C J J D) :
    fusionFPDim ℂ D = d J ^ 2 := by
  choose H b using fun Y : M => ModuleInternalHom.exists_rep (C := C) ℂ J Y
  let : (actionRight C J).Additive := Functor.additive_of_preserves_binary_products _
  let := SimpleClass.fintype ℂ C
  rw [pow_two,← internalHom_fpDim hd irr ss norm (fun Y => (b Y).some) J,
    fusionFPDim_sum_simples,fusionFPDim_sum_simples]
  exact Finset.sum_congr rfl fun i _ => by
    rw [(ModuleInternalHom.actingHomLinearEquiv ℂ h i.rep).finrank_eq,
      (ModuleInternalHom.actingHomLinearEquiv ℂ (b J).some i.rep).finrank_eq]

end CatLib.Frobenius.Local
