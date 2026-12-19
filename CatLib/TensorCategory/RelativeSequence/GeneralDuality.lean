/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:23:30 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.DualSliceTransport
public import CatLib.TensorCategory.RelativeSequence.InducedLineator

/-! # Dual exactness for every exact indecomposable base module -/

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
variable {k : Type v} [Field k] [IsAlgClosed k] {A B C M : Type*} {N : Type (v+1)}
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

variable {D E Q U : Type*} [Category.{v} D] [Category.{v} E] [Category.{v} Q] [Category.{v} U]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E] [FiniteTensorCategory k Q]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    (S : DeligneTensorProduct.{v,v+1} k Q L U)
    (c : DualModel k C L D)
local notation "P" => base T V

include c in
/-- Theorem 4.1 in specified tensor models. The base change, dual embedding,
restriction action and linear structure on the dual unit slice are all outputs. -/
theorem marked_duality [i.Full] [MonoidalLeftAction A M] [LinearModuleCategory A M k] (m0 : ∃ m : M, ¬ IsZero m) (l0 : ∃ l : L, ¬ IsZero l)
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
    (letI := RestrictAction.action i N; (slice T).LeftLinear A) →
    IsExactModuleAction A M → IsIndecomposableModuleCategory k A M → IsExact i T →
    ∀ (_a : DualModel k A M Q) (b : DualModel k B W E),
    letI := c.monoidal
    letI := c.evalAction
    letI := b.monoidal
    letI := (P).secondMonoidal F
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k)
      (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full)
      (z : j ⋙ b.equiv.functor ≅ c.equiv.functor ⋙ reversedFunctor ((P).secondLift F)),
      z.hom.IsMonoidal ∧ RestrictionModel i V S b.equiv ∧ JointTranslations E S ∧
      Nonempty (letI := RestrictAction.action j U; (slice S).LeftLinear D) ∧
      IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L ∧
      Extends j S ∧ IsExact j S := by
  let := rightAction T
  let := regularRight T
  let := additive T
  let := linear T
  intro F _ _ _
  let := RestrictAction.action F N
  let := RestrictAction.linear_of_endofunctors F
  let := (base T V).firstAction F
  let := base_linear T V F
  intro j0 ex ind h a b
  let := c.monoidal
  let := c.evalAction
  let := c.evalLinear el
  let := b.monoidal
  let := (P).secondMonoidal F
  have tr := (canonical T i F j0).2
  have ta := ind.transitive k ex
  have tc := il.transitive k el
  have tn := tr.extends_action.transitive h.1 ta
  have change := baseChange T V F
  have tw := change.transitive h.1 ta tc
  obtain ⟨m,hm⟩ := m0
  obtain ⟨s,_,_⟩ := (LocallyFinite.finite_length (k := k) m).exists_epi_simple hm
  obtain ⟨l,hl⟩ := l0
  obtain ⟨j,jm,ja,jt,jf,z,zm⟩ := dual_embedding T V c tc s.rep hl F b tn tw
  let := RestrictAction.action i W
  obtain ⟨act,⟨r⟩⟩ := mixed_lineator T V c i F b j z j0
  obtain ⟨_,_,res,t,⟨lin⟩⟩ := dual_slice_joint i b V S a j ex (ModuleWeight.exact k tw) act r
  have ext : Extends j S := by
    let := RestrictAction.action j U
    let := lin
    exact ⟨fun X x => ⟨μₗIso (slice S) X x⟩,(t.weak S).translate S⟩
  obtain ⟨_,ed,id',hd⟩ := dual_exact_of_full h tr.extends_action ta tc ⟨m,hm⟩ ⟨l,hl⟩
    a b c change (fun _ _ => ⟨Iso.refl _⟩) res ext lin
  exact ⟨inferInstance,inferInstance,j,jm,ja,jt,jf,z,zm,res,t,⟨lin⟩,ed,id',ext,hd⟩

include c in
/-- Theorem 4.1 in specified tensor models. The base change, dual embedding,
restriction action and linear structure on the dual unit slice are all outputs. -/
theorem general_duality [i.Full] (m0 : ∃ m : M, ¬ IsZero m) (l0 : ∃ l : L, ¬ IsZero l)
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
    ∀ (_a : DualModel k A M Q) (b : DualModel k B W E),
    letI := c.monoidal
    letI := c.evalAction
    letI := b.monoidal
    letI := (P).secondMonoidal F
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k)
      (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full)
      (z : j ⋙ b.equiv.functor ≅ c.equiv.functor ⋙ reversedFunctor ((P).secondLift F)),
      z.hom.IsMonoidal ∧ RestrictionModel i V S b.equiv ∧ JointTranslations E S ∧
      Nonempty (letI := RestrictAction.action j U; (slice S).LeftLinear D) ∧
      IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L ∧
      Extends j S ∧ IsExact j S := by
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
  intro ex ind dom nor a b
  have h := (of_kernel i T m0 F ker ex ind dom nor).1
  exact marked_duality i T V S c m0 l0 el il F (kernelSlice i T ker) ex ind h a b

end CatLib.RelativeSequence
