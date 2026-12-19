/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:53:16 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.KernelAction
public import CatLib.TensorCategory.RelativeSequence.NormalSubobject

/-! # From the original kernel and normality conditions to coherent exterior translations -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] [IsAlgClosed k] {A B C M : Type*} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,v+1} k C M N)

open ExteriorRight MonoidalOpposite

/-- Definition 3.1(ii) with the kernel acting on the unit slice.
The action, the linearity of the slice and all translations are constructed. -/
theorem of_kernel (nz : ∃ m : M, ¬ IsZero m) :
    letI := rightAction T
    letI := additive T
    letI := linear T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal] [F.Linear k] [PreservesFiniteColimits F],
    letI := RestrictAction.action F N
    letI := RestrictAction.linear_of_endofunctors F
    ∀ (ker : ∀ X, i.essImage X ↔ kernel B T X),
    letI := kernelAction i T ker
    letI := kernelLinear i T ker
    IsExactModuleAction A M → IsIndecomposableModuleCategory k A M →
    IsDominant F → (∀ X : B, NormalAt T X) →
    IsExact i T ∧ ExteriorTranslations i T := by
  let := rightAction T
  let := additive T
  let := linear T
  intro F _ _ _
  let := RestrictAction.action F N
  let := RestrictAction.linear_of_endofunctors F
  intro ker
  let := kernelAction i T ker
  let := kernelLinear i T ker
  intro ex ind dom nor
  have ta := ind.transitive k ex
  let j := kernelSlice i T ker
  have tr := (canonical T i F j).2
  have d : IsDominant (action B T) := (dominant_iff F (restriction T)).mpr dom
  have u (L : A) : Nonempty (slice T ⋙ actionLeft N (i.obj L) ≅ actionLeft M L ⋙ slice T) := by
    let := RestrictAction.action i N
    let := j
    exact ⟨NatIso.ofComponents (fun m => μₗIso (slice T) L m)
      (fun f => μₗ_naturality_right (slice T) L f)⟩
  exact ⟨⟨(tr.extends_action.surjective_iff_dominant u ta nz).mpr d,
    normal_iff_largest.mpr nor,ker⟩,tr⟩

end CatLib.RelativeSequence
