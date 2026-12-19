/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:46:50 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.TranslationQuotient
public import CatLib.TensorCategory.Module.ActionReconstruction

/-! # Exact recovery of the action from the quotient -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open DualModuleCategory
variable {k : Type v} [Field k] {Q E L : Type*} {W : Type (v+1)}
    [Category.{v} Q] [Category.{v} E] [Category.{v} L] [Category.{v} W]
    [FiniteTensorCategory k Q] [FiniteTensorCategory k E]
    [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    [MonoidalLeftAction E W] [LinearModuleCategory E W k]
    (T : DeligneTensorProduct.{v,v+1} k Q L W)
    (P : Q ⥤ ModuleFunctor E W W) [P.Monoidal]
    (p : translationFamily P (slice T) ≅ T.tensor.obj)

local notation "F" => fromTranslations T P p

open Functor.LaxMonoidal

/-- Reconstructing a quotient changes neither the evaluation action nor
its associativity or unit constraints. -/
theorem translation_evaluation :
    letI := rightAction T
    RestrictAction.action F W = (inferInstance : MonoidalLeftAction E W) := by
  let := rightAction T
  let a : (curriedActionMop E W).Monoidal :=
    (inferInstance : (F ⋙ curriedActionMop (DualModuleCategory Qᴹᵒᵖ W k) W).Monoidal)
  have h : a = curriedActionMopMonoidal E W := by
    apply RestrictAction.monoidal_equal
    · apply Quiver.Hom.unmop_inj
      ext w
      change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ (λₗ[E] w).inv = (λₗ[E] w).inv
      simp
    · intro X Y
      apply Quiver.Hom.unmop_inj
      ext w
      change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ (αₗ X Y w).inv = (αₗ X Y w).inv
      simp
  refine Eq.trans ?_ (RestrictAction.reconstruct E W)
  exact congrArg (fun r : (curriedActionMop E W).Monoidal =>
    letI := r
    actionOfMonoidalFunctorToEndofunctorMop (curriedActionMop E W)) h


variable [FiniteAbelianCategory k L] [FiniteAbelianCategory k W]

theorem fromTranslations_exact :
    letI := rightAction T
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  let := rightAction T
  have h := functor_exact (B := E) T
  let : PreservesFiniteLimits (F ⋙ restriction T) := h.1
  let : PreservesFiniteColimits (F ⋙ restriction T) := h.2.1
  exact ⟨preservesFiniteLimits_of_reflects_of_preserves _ (restriction T),
    preservesFiniteColimits_of_reflects_of_preserves _ (restriction T)⟩

variable [IsAlgClosed k] {D : Type*} [Category.{v} D] [FiniteTensorCategory k D]
    (i : D ⥤ E) [i.Monoidal]

/-- The functor in (5) induces the specified action, with the indicated
identification of the kernel module given by the linear unit slice. -/
def HasQuotient [MonoidalLeftAction D L] : Prop :=
  letI := rightAction T
  letI := additive T
  letI := linear T
  ∃ (G : E ⥤ DualModuleCategory Qᴹᵒᵖ W k) (_ : G.Monoidal) (_ : G.Linear k)
    (_ : PreservesFiniteLimits G) (_ : PreservesFiniteColimits G),
    RestrictAction.action G W = (inferInstance : MonoidalLeftAction E W) ∧ IsDominant G ∧
    letI := RestrictAction.action G W
    letI := RestrictAction.linear_of_endofunctors G
    (∀ X : E, NormalAt T X) ∧ (∀ X, i.essImage X ↔ kernel E T X) ∧
    Nonempty (letI := RestrictAction.action i W; (slice T).LeftLinear D)

theorem hasQuotient [MonoidalLeftAction D L] (tr : JointTranslations E T)
    (h : IsExact i T) (j : letI := RestrictAction.action i W; (slice T).LeftLinear D) :
    HasQuotient T i := by
  obtain ⟨P,⟨mon⟩,⟨p⟩⟩ := tr
  let := rightAction T
  let := additive T
  let := linear T
  obtain ⟨lim,col⟩ := fromTranslations_exact T P p
  have g : IsDominant (action E T) := by
    intro Y
    obtain ⟨X,q,ep⟩ := h.1 Y
    exact ⟨X,_,𝟙 _,q,inferInstance,ep⟩
  have n := normal_iff_largest.mp h.2.1
  have e := translation_evaluation T P p
  refine ⟨fromTranslations T P p,inferInstance,inferInstance,lim,col,e,
    (dominant_iff _ (restriction T)).mp g,n,h.2.2,?_⟩
  rw [e]
  exact ⟨j⟩

end CatLib.RelativeSequence.ExteriorRight
