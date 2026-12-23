/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:14:44 +08:00
-/
module

public import CatLib.TensorCategory.Module.Dimension.Regular
public import CatLib.TensorCategory.Module.DualLinearAction
public import CatLib.TensorCategory.Module.DualProjectors

/-! # Dimensions under the dual action

Every positive module dimension on a transitive module category scales
under a module endofunctor by its Frobenius–Perron dimension in the dual.
This argument does not choose a normalization for either action.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleWeight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxSize 4096
universe v
variable {k : Type*} [Field k] [IsAlgClosed k] {C M : Type*}
    [Category.{v} C] [Category.{v} M] [FiniteTensorCategory k C] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    {d : M → ℝ} (a : Positive k C d) (ex : IsExactModuleAction C M)
    (ind : IsIndecomposableModuleCategory k C M)
    [Nonempty (SimpleClass M)]
local notation "D" => DualModuleCategory C M k

include a in
theorem Positive.dual_dimension (Y : D) (m : M) :
    letI := DualModuleCategory.finiteTensorOfExact k ex ind
    d (Y ⊙ₗ m) = fpDim k Y * d m := by
  have tr := ind.transitive k ex
  let := DualModuleCategory.finiteTensorOfExact k ex ind
  let := DualModuleCategory.linearModuleCategory k ex
  let := (DualModuleCategory.finiteTensorOfExact k ex ind).rigid
  have scales (X : D) : ∃ c : ℝ, ∀ n : M, d (X ⊙ₗ n) = c * d n := by
    let R := actionLeft M X
    obtain ⟨_,_⟩ := actionLeft_exact (M := M) X
    exact scalar a tr R (fun Z n =>
      ⟨(Functor.LeftLinear.μₗIso X.unmop.obj.toFunctor Z n).symm⟩)
  choose r h using scales
  let i := Classical.arbitrary (SimpleClass M)
  have p : 0 < d i.rep := a.pos (Simple.not_isZero _)
  let F := actionRight (D) i.rep
  rw [h]
  congr 1
  apply character k r
  · intro X Z f
    apply mul_right_cancel₀ p.ne'
    rw [← h,← h]
    exact a.iso (F.mapIso f)
  · intro S hs
    apply mul_right_cancel₀ p.ne'
    rw [add_mul,← h,← h,← h]
    exact a.add _ (hs.map_of_exact F)
  · intro X Z
    apply mul_right_cancel₀ p.ne'
    rw [mul_assoc,← h,← h,← h]
    exact a.iso (αₗ X Z i.rep)
  · apply mul_right_cancel₀ p.ne'
    rw [← h,one_mul]
    exact a.iso (λₗ[D] i.rep)
  · intro X
    apply nonneg_of_mul_nonneg_left _ p
    rw [← h]
    by_cases z : IsZero (X ⊙ₗ i.rep)
    · exact (a.zero z).ge
    exact (a.pos z).le

end CatLib.ModuleWeight
