/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:43:08 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GaloisDimension
public import CatLib.TensorCategory.Module.FusionInternalHom

/-! # Spherical dimensions of internal endomorphism objects -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom.Spherical
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {C M : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)]
    (ss : ∀ Y : M, IsFiniteSemisimple Y)

omit [FiniteAbelianCategory ℂ M] in
include ss in
/-- Evaluate an additive function by the multiplicities of simple quotients.
This applies in particular to Hom dimensions after restriction of scalars. -/
private theorem sum_of_additive {d : M → ℂ} [LocallyFinite ℂ M]
    (add : ∀ {X : M} {n : ℕ} {V : Fin n → M}, (X ≅ ⨁ V) → d X = ∑ j, d (V j)) (Y : M) :
    (∑ i : SimpleClass M, (Module.finrank ℂ (Y ⟶ i.rep) : ℂ) * d i.rep) = d Y := by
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

variable [Fintype (SimpleClass C)]

variable {J : M} {H : M → C} (a : ∀ Y, ModuleInternalHom C J Y (H Y))

omit [FiniteAbelianCategory ℂ M] in
include ss a in
theorem hom_sum (p : PivotalStructure C) (F : M ⥤ C) [F.Additive]
    (act : ∀ X : C, ∀ Y : M, Nonempty (F.obj (X ⊙ₗ Y) ≅ X ⊗ F.obj Y)) :
    (∑ i : SimpleClass M, pivotalDimension ℂ p (H i.rep) * pivotalDimension ℂ p (F.obj i.rep)) =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) * pivotalDimension ℂ p (F.obj J) := by
  let : (actionRight C J).Additive := Functor.additive_of_preserves_binary_products _
  rw [Finset.sum_mul]
  conv_lhs =>
    enter [2,i]
    rw [pivotalDimension_sum_simples,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  calc
    _ = pivotalDimension ℂ p U.rep *
        ∑ i : SimpleClass M, (Module.finrank ℂ (U.rep ⊙ₗ J ⟶ i.rep) : ℂ) * pivotalDimension ℂ p (F.obj i.rep) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(ModuleInternalHom.actingHomLinearEquiv ℂ (a i.rep) U.rep).finrank_eq]
      ring
    _ = _ := by
      have e : ∀ {X : M} {n : ℕ} {V : Fin n → M}, (X ≅ ⨁ V) →
          pivotalDimension ℂ p (F.obj X) = ∑ j, pivotalDimension ℂ p (F.obj (V j)) := by
        intro X n V w
        exact (congrArg _ (pivotalDimension_iso p (F.mapIso w ≪≫ F.mapBiproduct V))).trans
          (pivotalDimension_biproduct ℂ p _)
      rw [sum_of_additive (d := fun Y => pivotalDimension ℂ p (F.obj Y)) ss e, pow_two, mul_assoc,
        ← pivotalDimension_tensor ℂ p U.rep (F.obj J)]
      exact congrArg (pivotalDimension ℂ p U.rep * ·)
        (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (pivotalDimension_iso p (act U.rep J).some))

omit [FiniteAbelianCategory ℂ M] in
include ss a in
/-- If an additive module functor detects a nonzero dimension at J, then
the internal endomorphism object of J has nonzero dimension as well. -/
theorem end_ne_zero (p : PivotalStructure C) (sp : p.IsSpherical) (F : M ⥤ C) [F.Additive]
    (act : ∀ X : C, ∀ Y : M, Nonempty (F.obj (X ⊙ₗ Y) ≅ X ⊗ F.obj Y))
    (nz : pivotalDimension ℂ p (F.obj J) ≠ 0) : pivotalDimension ℂ p (H J) ≠ 0 := by
  intro z
  let d (i : SimpleClass M) := pivotalDimension ℂ p (H i.rep)
  have e : (∑ i, d i * d i) = 0 := by
    have w := hom_sum ss a p (ModuleInternalHom.functor a)
      (fun X Y => ⟨(ModuleInternalHom.lineator a X Y).symm⟩)
    exact w.trans (mul_eq_zero_of_right _ z)
  have r (i) : d i * d i = (Complex.normSq (d i) : ℂ) := by
    rw [← Complex.mul_conj, show starRingEnd ℂ (d i) = d i from sphericalDimension_real p sp _]
  simp_rw [r, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at e
  have van (i) : d i = 0 := Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp e i
      (Finset.mem_univ _))
  apply mul_ne_zero (sphericalGlobalDimension_ne_zero p sp) nz
  rw [← hom_sum ss a p F act]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (van i) _

end CatLib.ModuleInternalHom.Spherical
