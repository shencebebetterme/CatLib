/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:50:34 +08:00
-/
module

public import CatLib.FusionCategory.Center.NondegenerateRepresentative
public import CatLib.FusionCategory.Center.FullCenterBlocks

/-! # Nonvanishing of the spherical dimension of the full center -/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction ModuleInternalHom FusionCenter
open Bimodule FrobeniusPairing
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  (p : PivotalStructure C) (sp : p.IsSpherical)
  (A : Mon C) [Simple ((toActionModules A A).obj (Bimod.regular A))]
  (nd : Nondegenerate p A.X) (P : FullCenter A.X)

local notation "M" => RightModules A.X
local instance (m : M) : (actionRight C m).Additive :=
  Functor.additive_of_preserves_binary_products _

include sp nd in
/-- The dimension of each internal end, multiplied by the global dimension,
is a sum of squares. No cancellation between different blocks is possible. -/
theorem dimension_ne_zero : pivotalDimension ℂ p P.obj.1 ≠ 0 := by
  let := RightModules.finiteAbelian ℂ A
  let := RightModules.linearModuleCategory ℂ A.X
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (M)
  obtain ⟨ne,ss,irr⟩ := simple_modules A
  choose H a using fun (i : SimpleClass (M)) (Y : M) => exists_rep (C := C) ℂ i.rep Y
  let h (i : SimpleClass (M)) (Y : M) := (a i Y).some
  let r (i : SimpleClass (M)) := h i i.rep
  let := P.joint_isIso r ss irr
  have blocks : pivotalDimension ℂ p P.obj.1 =
      ∑ i : SimpleClass (M), pivotalDimension ℂ p (H i i.rep) :=
    (congrArg _ (pivotalDimension_iso p (asIso (P.joint r)))).trans
      (pivotalDimension_biproduct ℂ p _)
  let d (i j : SimpleClass (M)) := pivotalDimension ℂ p (H i j.rep)
  have diagonal (i) : d i i ≠ 0 := by
    apply Spherical.end_ne_zero ss (h i) p sp (rightModuleMonad A.X).forget
      (fun _ _ => ⟨Iso.refl _⟩)
    intro z
    apply module_dimension ℂ p nd i.rep
    have w := (map_eq_zero_iff (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
      (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm.injective).mp z
    exact congrArg End.asHom w
  have pos : 0 < ∑ i, ∑ j, Complex.normSq (d i j) := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    apply Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    exact ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr (diagonal i)⟩
  have e : ((∑ i, ∑ j, Complex.normSq (d i j) : ℝ) : ℂ) =
      (∑ u : SimpleClass C, pivotalDimension ℂ p u.rep ^ 2) * pivotalDimension ℂ p P.obj.1 := by
    rw [blocks,Finset.mul_sum,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_sum]
    refine Eq.trans ?_ (Spherical.hom_sum ss (h i) p (ModuleInternalHom.functor (h i))
      (fun X Y => ⟨(ModuleInternalHom.lineator (h i) X Y).symm⟩))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.mul_conj,show starRingEnd ℂ (d i j) = d i j from sphericalDimension_real p sp _]
    rfl
  intro z
  rw [z,mul_zero,Complex.ofReal_eq_zero] at e
  exact pos.ne' e

end CatLib.FullCenter
