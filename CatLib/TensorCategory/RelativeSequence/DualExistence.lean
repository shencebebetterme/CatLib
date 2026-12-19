/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:26:22 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.GeneralDuality
public import CatLib.TensorCategory.RelativeSequence.TranslationEvaluation
public import CatLib.TensorCategory.Center.FiniteProducts

/-! # Existence of dual exact sequences in the functor presentation -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe a b c m
variable {k : Type v} [Field k] [IsAlgClosed k] {A : Type a} {B : Type b} {C : Type c} {M : Type m} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,v+1} k C M N)
variable {L W : Type (v+1)} [Category.{v} L] [Category.{v} W]
    [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    (V : DeligneTensorProduct.{v,v+1} k L M W)
    [FiniteAbelianCategory k L] [FiniteAbelianCategory k W]
open ExteriorRight

local notation "P" => base T V

/-- Construct the three tensor duals, their Deligne product and both
arrows of (8) from Definition 3.1(ii). -/
theorem exists_general_duality [i.Full] (m0 : ∃ m : M, ¬ IsZero m) (l0 : ∃ l : L, ¬ IsZero l)
    (el : IsExactModuleAction C L) (il : IsIndecomposableModuleCategory k C L) :
    letI := rightAction T
    letI := regularRight T
    letI := additive T
    letI := linear T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal] [F.Linear k] [PreservesFiniteColimits F],
    letI := RestrictAction.action F N
    letI := RestrictAction.linear_of_endofunctors F
    letI := (base T V).firstAction F
    letI := base_linear T V F
    ∀ (ker : ∀ X, i.essImage X ↔ kernel B T X),
    letI := kernelAction i T ker
    letI := kernelLinear i T ker
    IsExactModuleAction A M → IsIndecomposableModuleCategory k A M →
    IsDominant F → (∀ X : B, NormalAt T X) →
    ∃ (D : Type (max c (v+1))) (_ : Category.{v} D) (_ : FiniteTensorCategory k D)
      (E : Type (max b (v+1))) (_ : Category.{v} E) (_ : FiniteTensorCategory k E)
      (Q : Type (max a m v)) (_ : Category.{v} Q) (_ : FiniteTensorCategory k Q)
      (U : Type (v+1)) (_ : Category.{v} U) (_ : Abelian U) (_ : Linear k U)
      (_ : FiniteAbelianCategory k U) (S : DeligneTensorProduct.{v,v+1} k Q L U)
      (_ : DualModel k A M Q) (b : DualModel k B W E) (c : DualModel k C L D),
    letI := c.monoidal
    letI := c.evalAction
    letI := b.monoidal
    letI := (P).secondMonoidal F
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k)
      (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full)
      (z : j ⋙ b.equiv.functor ≅ c.equiv.functor ⋙ reversedFunctor ((P).secondLift F)),
      z.hom.IsMonoidal ∧ RestrictionModel i V S b.equiv ∧ Translations E S ∧
      Nonempty (letI := RestrictAction.action j U; (slice S).LeftLinear D) ∧
      IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L ∧
      Extends j S ∧ IsExact j S ∧ HasQuotient S j := by
  let := rightAction T
  let := regularRight T
  let := additive T
  let := linear T
  intro F _ _ _
  let := RestrictAction.action F N
  let := RestrictAction.linear_of_endofunctors F
  let := (base T V).firstAction F
  let := base_linear T V F
  intro ker
  let := kernelAction i T ker
  let := kernelLinear i T ker
  intro ex ind dom nor
  obtain ⟨_,_,ew,iw,_⟩ := general_base_change i T V m0 el il F ker ex ind dom nor
  have nw : ∃ w : W, ¬ IsZero w := by
    obtain ⟨x,hx⟩ := l0
    obtain ⟨y,hy⟩ := m0
    obtain ⟨s,_,_⟩ := (LocallyFinite.finite_length (k := k) x).exists_epi_simple hx
    obtain ⟨t,_,_⟩ := (LocallyFinite.finite_length (k := k) y).exists_epi_simple hy
    exact ⟨(V.exteriorSimpleEquiv (s,t)).rep,Simple.not_isZero _⟩
  obtain ⟨Q,_,_,a,_⟩ := DualModel.exists_evaluation ex ind m0
  obtain ⟨D,_,_,c,_⟩ := DualModel.exists_evaluation el il l0
  obtain ⟨E,_,_,b,_⟩ := DualModel.exists_evaluation ew iw nw
  obtain ⟨U,_,_,_,_,⟨S⟩⟩ := exists_finiteAbelianDeligne.{v,v+1} k Q L
  let := c.monoidal
  let := c.evalAction
  let := b.monoidal
  let := (P).secondMonoidal F
  obtain ⟨act,lin,j,jm,ja,jt,jf,z,zm,res,tr,⟨sl⟩,ed,id',ext,hd⟩ :=
    general_duality i T V S c m0 l0 el il F ker ex ind dom nor a b
  exact ⟨D,inferInstance,inferInstance,E,inferInstance,inferInstance,Q,inferInstance,inferInstance,
    U,inferInstance,inferInstance,inferInstance,inferInstance,S,a,b,c,
    act,lin,j,jm,ja,jt,jf,z,zm,res,tr.weak S,⟨sl⟩,ed,id',ext,hd,hasQuotient S j tr hd sl⟩

end CatLib.RelativeSequence
