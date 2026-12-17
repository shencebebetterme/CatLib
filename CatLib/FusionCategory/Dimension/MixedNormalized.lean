/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:18:09 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Mixed
public import CatLib.TensorCategory.Module.MoritaRestrictAlong

/-! # Normalization of the mixed module category

Postcomposition realizes its dual, hence the precomposition action is
indecomposable. Its normalized dimension is the ratio of the normalized
dimensions of the evaluation and the original module object.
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


attribute [local instance] RightExactModuleFunctor.abelian RightExactModuleFunctor.finiteAbelian

include sm sn im inn in
omit [Fintype (SimpleClass M)] [Fintype (SimpleClass N)] in
/-- Indecomposability and semisimplicity survive Morita transport. -/
theorem mixed_semisimple :
    (∀ F : K, IsFiniteSemisimple F) ∧ Nonempty (SimpleClass K) ∧
      IsIndecomposableSemisimpleAction (C := D) (M := K) := by
  have em : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple sm _
  have en : IsExactModuleAction C N := fun _ _ _ => projective_of_semisimple sn _
  let := fusion ℂ sm im
  let := fusion ℂ sn inn
  let dM := FusionCategory.reverseTensor (C := A) (k := ℂ)
  let := dM.rigid
  let dN := FusionCategory.reverseTensor (C := DualModuleCategory C N ℂ) (k := ℂ)
  let := dN.rigid
  let := precompositionLinearModuleCategory ℂ em en
  let : Projective (𝟙_ D) := FusionCategory.projective ℂ _
  have sk := (precompositionExact ℂ em en).semisimple ℂ
  let m := Classical.arbitrary (SimpleClass M)
  have faithful := faithful_of_nonzero ℂ (C := C) (M := M) ⟨m.rep, Simple.not_isZero m.rep⟩
  let p := mopMopEquivalence (RightExactModuleFunctor C N N ℂ)
  let : p.functor.Linear ℂ := { map_smul _ _ := rfl }
  let H := moritaHomEquivalence ℂ M em en en faithful
  let : H.functor.Monoidal := moritaHom_monoidal ℂ M en
  let : H.functor.Linear ℂ := moritaHom_linear ℂ M en en
  let E := p.trans H
  let : E.functor.Monoidal := inferInstanceAs (p.functor ⋙ H.functor).Monoidal
  let : E.functor.Linear ℂ := inferInstanceAs ((p.functor ⋙ H.functor).Linear ℂ)
  let v := MoritaDualEquivalence.ofEndEquivalence ℂ E
  exact ⟨sk, v.nonempty_simples sk, v.indecomposable sk⟩

include hd ht sm sn im inn nm nn in
/-- On the mixed module category, normalized FP dimension is exactly
the scale factor by which a functor carries the two dimension vectors. -/
theorem mixed_dimension [Fintype (SimpleClass K)] :
    letI := fusion ℂ sm im
    letI := FusionCategory.reverseTensor (C := A) (k := ℂ)
    letI := (FusionCategory.reverseTensor (C := A) (k := ℂ)).rigid
    ∃ w : K → ℝ, IsModuleFPDimension (C := D) ℂ w ∧
      (∑ j : SimpleClass K, w j.rep ^ 2) = fusionGlobalFPDim (C := D) ℂ ∧
      ∀ (F : K) (m : M), t (F.obj.toFunctor.obj m) = w F * d m := by
  have em : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple sm _
  have en : IsExactModuleAction C N := fun _ _ _ => projective_of_semisimple sn _
  let := fusion ℂ sm im
  let := (fusion ℂ sm im).rigid
  let dM := FusionCategory.reverseTensor (C := A) (k := ℂ)
  let := dM.rigid
  let := precompositionLinearModuleCategory ℂ em en
  obtain ⟨sk, nz, ik⟩ := mixed_semisimple sm sn im inn
  obtain ⟨w, ⟨hw, nw⟩, _⟩ := existsUnique_moduleFPDimension ℂ ik sk
  refine ⟨w, hw, nw, fun F m => ?_⟩
  let G := rightAdjointData F en
  let E := mopMopEquivalence (RightExactModuleFunctor C M M ℂ)
  let P : D := E.inverse.obj ((postcompose M G.1).obj F)
  let a : ModuleInternalHom D F F P :=
    (E.toAdjunction.comp (G.2.postcomposeAdjunction M)).representableBy F
  have h := internalEnd_fpDim hw ik sk nw a
  obtain ⟨c, pc, f, g⟩ := mixed_adjoint_scale hd ht sm sn im inn nm nn F G.1 G.2.adj
  have eq : c = w F := by
    let x := Classical.arbitrary (SimpleClass M)
    have eval := dimension_evaluation hd sm im nm P.unmop x.rep
    change d (G.1.obj.toFunctor.obj (F.obj.toFunctor.obj x.rep)) =
      fusionFPDim ℂ P.unmop * d x.rep at eval
    rw [g, f, ← fusionFPDim_reverse ℂ P, h, ← mul_assoc, ← pow_two] at eval
    have sq := mul_right_cancel₀ (hd.simple_pos x).ne' eval
    nlinarith [hw.nonneg (sk F)]
  rw [f, eq]

end CatLib.DualModuleCategory
