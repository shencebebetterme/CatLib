/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:34:15 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.FromTranslations
public import CatLib.TensorCategory.RelativeSequence.FromKernel

/-! # Dual fusion factorization from a dominant tensor functor -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor ClosedSimpleClasses
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe a b c m
variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {A : Type a} {B : Type b} {C : Type c}
    {M : Type m} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    (T : DeligneTensorProduct.{v,v+1} k C M N)

open ExteriorRight

section
variable [MonoidalLeftAction A M] [LinearModuleCategory A M k]

/-- The forward factorization theorem in the functor presentation.
Dominance and index less than two imply the exactness needed for the
two fully faithful embeddings. -/
theorem fusion_factorization_of_functor
    (ta : TransitiveAction A M) (m0 : ∃ x : M, ¬ IsZero x)
    (lt : globalFPDim k B / (globalFPDim k A * globalFPDim k C) < 2) :
    letI := rightAction T
    letI := additive T
    letI := linear T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal] [F.Linear k] [PreservesFiniteColimits F],
    letI := RestrictAction.action F N
    letI := RestrictAction.linear_of_endofunctors F
    IsDominant F →
    (letI := RestrictAction.action i N
     (slice T).LeftLinear A) →
    ∃ (D : Type (max c v)) (_ : Category.{v} D) (_ : FusionCategory k D)
      (E : Type (max b (v+1))) (_ : Category.{v} E) (_ : FusionCategory k E)
      (Q : Type (max a m v)) (_ : Category.{v} Q) (_ : FusionCategory k Q)
      (_ : DualModel k A M Q) (_ : DualModel k B N E) (_ : DualModel k C C D)
      (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (ffj : j.FullyFaithful)
      (q : Q ⥤ E) (_ : q.Monoidal) (_ : q.Additive) (_ : IsTensorFunctor k q) (ffq : q.FullyFaithful),
      (FusionImage.classes k j ffj).ExactFactorization (FusionImage.classes k q ffq) := by
  let := rightAction T
  let := additive T
  let := linear T
  intro F _ _ _
  let := RestrictAction.action F N
  let := RestrictAction.linear_of_endofunctors F
  intro dom j
  have h := ((exactness T i ta m0 F j).2).mpr ⟨dom,lt⟩
  exact exists_fusion_dual_factorization h ta m0 (canonical T i F j).2

end

/-- Forward dual factorization from Definition 3.1(ii). The kernel acts on M
through the given functor. No slice lineator or translation data are inputs. -/
theorem fusion_factorization_of_sequence (m0 : ∃ m : M, ¬ IsZero m) :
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
    ∃ (D : Type (max c v)) (_ : Category.{v} D) (_ : FusionCategory k D)
      (E : Type (max b (v+1))) (_ : Category.{v} E) (_ : FusionCategory k E)
      (Q : Type (max a m v)) (_ : Category.{v} Q) (_ : FusionCategory k Q)
      (_ : DualModel k A M Q) (_ : DualModel k B N E) (_ : DualModel k C C D)
      (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (ffj : j.FullyFaithful)
      (q : Q ⥤ E) (_ : q.Monoidal) (_ : q.Additive) (_ : IsTensorFunctor k q) (ffq : q.FullyFaithful),
      (FusionImage.classes k j ffj).ExactFactorization (FusionImage.classes k q ffq) := by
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
  obtain ⟨h,tr⟩ := of_kernel i T m0 F ker ex ind dom nor
  exact exists_fusion_dual_factorization h (ind.transitive k ex) m0 tr

end CatLib.RelativeSequence
