/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:15:03 +08:00
-/
module

public import CatLib.FusionCategory.Center.MixedOverlap
public import CatLib.FusionCategory.Dimension.ReverseTensor
public import CatLib.FusionCategory.Frobenius.LocalInternalEnd
public import CatLib.FusionCategory.Finiteness.ModuleTables
public import CatLib.TensorCategory.Module.MoritaReflection

/-! # Dimensions of the objects of a category of module functors

For normalized module dimensions, an equivariant functor F from M to
N multiplies dimensions by a constant. The right adjoint has the same
constant. The internal end of F for precomposition is its composite with
the right adjoint. Its dimension therefore identifies the constant with
the normalized dimension of F over the reverse dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Frobenius.Local RightExactModuleFunctor
open scoped MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

universe u v w z
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M ℂ] [FiniteAbelianCategory ℂ M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear ℂ N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N ℂ] [FiniteAbelianCategory ℂ N]

local notation "A" => DualModuleCategory C M ℂ
local notation "D" => (DualModuleCategory C M ℂ)ᴹᵒᵖ
local notation "K" => RightExactModuleFunctor C M N ℂ

variable [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    [Fintype (SimpleClass N)] [Nonempty (SimpleClass N)]
    {d : M → ℝ} {t : N → ℝ}
    (hd : IsModuleFPDimension (C := C) ℂ d) (ht : IsModuleFPDimension (C := C) ℂ t)
    (sm : ∀ m : M, IsFiniteSemisimple m) (sn : ∀ n : N, IsFiniteSemisimple n)
    (im : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (inn : IsIndecomposableSemisimpleAction (C := C) (M := N))
    (nm : ∑ i : SimpleClass M, d i.rep ^ 2 = fusionGlobalFPDim (C := C) ℂ)
    (nn : ∑ i : SimpleClass N, t i.rep ^ 2 = fusionGlobalFPDim (C := C) ℂ)

include hd ht sm sn im in
omit [FiniteAbelianCategory ℂ M] [FiniteAbelianCategory ℂ N] [Fintype (SimpleClass N)]
    [Nonempty (SimpleClass N)] [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ] in
/-- A module functor carries one dimension vector to a nonnegative
multiple of the other. -/
theorem mixed_scale (F : K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ m, t (F.obj.toFunctor.obj m) = c * d m := by
  let T := F.obj.toFunctor
  let : T.Additive := rightExactFunctor_le_additiveFunctor _ _ T F.property.1
  have h : IsModuleFPDimension (C := C) ℂ (fun m => t (T.obj m) + d m) := {
    simple_pos i := add_pos_of_nonneg_of_pos (ht.nonneg (sn _)) (hd.simple_pos i)
    sum e := by
      rw [ht.sum (T.mapIso e ≪≫ T.mapBiproduct _), hd.sum e, Finset.sum_add_distrib]
      rfl
    action X m := by
      rw [ht.iso (Functor.LeftLinear.μₗIso T X m).symm (sn _), ht.action, hd.action, mul_add] }
  obtain ⟨a, _, ha⟩ := hd.proportional h im sm
  have eq (m : M) : t (T.obj m) = (a - 1) * d m := by linarith [ha m]
  refine ⟨a - 1, ?_, eq⟩
  let i := Classical.arbitrary (SimpleClass M)
  exact nonneg_of_mul_nonneg_left ((eq i.rep) ▸ ht.nonneg (sn (T.obj i.rep))) (hd.simple_pos i)

include hd ht sm sn im inn nm nn in
omit [FiniteAbelianCategory ℂ M] [FiniteAbelianCategory ℂ N] in
/-- A pair of adjoint module functors have the same scale when both
dimension vectors have squared norm equal to the global dimension. -/
theorem mixed_adjoint_scale (F : K) (G : RightExactModuleFunctor C N M ℂ)
    (adj : F.obj.toFunctor ⊣ G.obj.toFunctor) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ m, t (F.obj.toFunctor.obj m) = c * d m) ∧
      ∀ n, d (G.obj.toFunctor.obj n) = c * t n := by
  obtain ⟨a, pa, ha⟩ := mixed_scale hd ht sm sn im F
  obtain ⟨b, _, hb⟩ := mixed_scale ht hd sn sm inn G
  have nz : fusionGlobalFPDim (C := C) ℂ ≠ 0 := by
    rw [← nm]
    exact (Finset.sum_pos (fun i _ => sq_pos_of_pos (hd.simple_pos i)) Finset.univ_nonempty).ne'
  let : F.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  let : F.obj.toFunctor.Linear ℂ := F.property.2
  let : G.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ G.property.1
  let : G.obj.toFunctor.Linear ℂ := G.property.2
  have eq : a = b := by
    apply mul_right_cancel₀ nz
    conv_lhs => rw [← nm, Finset.mul_sum]
    conv_rhs => rw [← nn, Finset.mul_sum]
    simp_rw [pow_two, ← mul_assoc, ← ha, ← hb]
    conv_lhs => enter [2, i]; rw [← dim_sum ht sn, Finset.sum_mul]
    conv_rhs => enter [2, j]; rw [← dim_sum hd sm, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← (LinearAdjunction.homEquiv ℂ adj i.rep j.rep).finrank_eq,
      (sm _).finrank_simple_swap ℂ i]
    ring
  exact ⟨a, pa, ha, eq.symm ▸ hb⟩

include hd sm im nm in
/-- Evaluation on M multiplies dimensions by the FP dimension in its dual. -/
theorem dimension_evaluation (G : A) (m : M) :
    letI := fusion ℂ sm im
    letI := (fusion ℂ sm im).rigid
    d (G.unmop.obj.toFunctor.obj m) = fusionFPDim ℂ G * d m := by
  let := fusion ℂ sm im
  let := (fusion ℂ sm im).rigid
  let i := Classical.arbitrary (SimpleClass M)
  let h := ModuleInternalHom.fusionWitness (C := C) ℂ i.rep
  let V := unmopFunctor (RightExactModuleFunctor C M M ℂ) ⋙
    RightExactModuleFunctor.evaluation ℂ C M i.rep ⋙ ModuleInternalHom.functor h
  let a := d i.rep ^ 2
  have nz : a ≠ 0 := (sq_pos_of_pos (hd.simple_pos i)).ne'
  let w (P : A) := fusionFPDim ℂ (V.obj P) / a
  have scale (P : A) (n : M) : d (P.unmop.obj.toFunctor.obj n) = w P * d n := by
    obtain ⟨c, _, hc⟩ := mixed_scale hd hd sm sm im P.unmop
    have val : fusionFPDim ℂ (V.obj P) = c * a := by
      refine (internalHom_fpDim hd im sm nm h (P.unmop.obj.toFunctor.obj i.rep)).trans ?_
      rw [hc]
      unfold a
      ring
    simpa only [w, val, mul_div_cancel_right₀ c nz] using hc n
  let (P : A) : Projective P := FusionCategory.projective ℂ _
  obtain ⟨_, _⟩ := exact_of_all_projective V
  let χ := GrothendieckRing.lift w (fun e => congrArg (· / a) (fusionFPDim_iso ℂ (V.mapIso e)))
    (fun S h => by
      have add := congrArg (fusionFPCharacter ℂ) (GrothendieckRing.of_shortExact (S.map V) (h.map_of_exact V))
      simp only [map_add, fusionFPCharacter_of] at add
      exact (congrArg (· / a) add).trans (add_div ..))
    (fun P Q => by
      apply mul_right_cancel₀ (hd.simple_pos i).ne'
      rw [← scale, mul_assoc, ← scale, ← scale]
      rfl)
    (by
      apply mul_right_cancel₀ (hd.simple_pos i).ne'
      rw [← scale, one_mul]
      rfl)
  have val (P : A) : χ (GrothendieckRing.of P) = w P := GrothendieckRing.lift_of ..
  have pos (j : SimpleClass A) : 0 ≤ χ (GrothendieckRing.of j.rep) := by
    rw [val]
    exact div_nonneg (TensorCategory.FrobeniusPerron.FPdim_nonneg _) (sq_nonneg _)
  rw [← fusionFPDim_unique ℂ χ pos G, val]
  exact scale G m

end CatLib.DualModuleCategory
