/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:51:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExteriorGenerator
public import CatLib.TensorCategory.RelativeSequence.RestrictionAction

/-! # The mixed module functor model of the dual product -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A B M W : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {L Q U : Type*} [Category.{v} L] [Category.{v} Q] [Category.{v} U]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [FiniteTensorCategory k Q]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    (V : DeligneTensorProduct.{v,max (v+1) l} k L M W)
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q L U)
    (a : DualModel k A M Q)


/-- The mixed functor model follows from A-linearity of exterior
multiplication on W. No action on the dual product U is assumed. -/
theorem ExteriorModel.of_action (ex : IsExactModuleAction A M)
    (h : letI := RestrictAction.action i W; MixedRankOne.ExteriorAction A V) :
    ExteriorModel i V S a := by
  let := RestrictAction.action i W
  let := RestrictAction.linearOfTensorFunctor i W k
  let := a.linear
  let := a.monoidal
  let G := a.equiv.trans (unmopEquiv _)
  let : G.functor.Linear k := inferInstanceAs ((a.equiv.functor ⋙ unmopFunctor _).Linear k)
  obtain ⟨e,lin,⟨φ⟩⟩ := h.comparison G S ex
  let t (x : L) : e.functor.obj ((slice S).obj x) ≅ h.inclusion.obj x :=
    φ.app (𝟙_ Q,x) ≪≫ (postcompose M (h.inclusion.obj x)).mapIso
      ((unmopFunctor _).mapIso (Functor.Monoidal.εIso a.equiv.functor).symm) ≪≫
      ObjectProperty.isoMk _ (ModuleFunctor.idComp (h.inclusion.obj x).obj)
  let F := (rightExactModuleFunctor A M W k).ι ⋙ ModuleFunctor.forget
  exact ⟨e,lin,fun x => ⟨F.mapIso (t x).symm⟩,fun X x => ⟨φ.app (X,x) ≪≫
    (precompose W (a.equiv.functor.obj X).unmop).mapIso (t x).symm⟩⟩

variable [IsAlgClosed k] {E : Type*} [Category.{v} E] [FiniteTensorCategory k E] {C N D : Type*}
    [Category.{v} C] [Category.{v} N] [Category.{v} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    [MonoidalLeftAction D L] [LinearModuleCategory D L k]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}

include a in
/-- Duality with the mixed equivalence constructed from the action
of A on exterior products. -/
theorem dual_of_exterior (d : DualModel k B W E) [i.Full] (h : IsExact i T) (e : Extends i T)
    (ta : TransitiveAction A M) (tc : TransitiveAction C L)
    (m : ∃ x : M, ¬ IsZero x) (l : ∃ x : L, ¬ IsZero x)
    (c : DualModel k C L D) (change : BaseChange B T V)
    (ev : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x))
    (act : letI := RestrictAction.action i W; MixedRankOne.ExteriorAction A V) :
    ∃ (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k),
      RestrictionModel i V S d.equiv ∧
      ∀ (j : D ⥤ E) [j.Additive] [j.Monoidal] [IsTensorFunctor k j],
        EmbeddingModel j S c.equiv →
        (letI := RestrictAction.action j U; (slice S).LeftLinear D) →
        Extends j S ∧ j.Full ∧ IsExact j S :=
  dual_action i d V S a h e ta tc m l c change ev
    (ExteriorModel.of_action i V S a (ModuleWeight.exact k ta) act)

end CatLib.RelativeSequence
