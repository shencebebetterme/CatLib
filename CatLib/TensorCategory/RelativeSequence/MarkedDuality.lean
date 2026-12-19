/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:50:47 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.DualExistence

/-! # General duality with the endpoint module actions fixed -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 2000000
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
variable {L : Type (v+1)} [Category.{v} L] [Abelian L] [Linear k L]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k] [FiniteAbelianCategory k L]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {D Q : Type*} [Category.{v} D] [Category.{v} Q]
    [FiniteTensorCategory k D] [FiniteTensorCategory k Q]
    (a : DualModel k A M Q) (c : DualModel k C L D)
open ExteriorRight

include a in
/-- Dualize while retaining the specified module actions. The choices of
the endpoint tensor models are independent of the middle category. -/
theorem dual_on [i.Full]
    {U : Type (v+1)} [Category.{v} U] [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    (S : DeligneTensorProduct.{v,v+1} k Q L U) (m0 : ∃ m : M, ¬ IsZero m) (l0 : ∃ l : L, ¬ IsZero l)
    (ex : IsExactModuleAction A M) (ind : IsIndecomposableModuleCategory k A M)
    (el : IsExactModuleAction C L) (il : IsIndecomposableModuleCategory k C L)
    (h : IsExact i T) (q : HasQuotient T i) :
    letI := c.evalAction
    ∃ (W : Type (v+1)) (_ : Category.{v} W) (_ : Abelian W) (_ : Linear k W)
      (_ : FiniteAbelianCategory k W) (_ : MonoidalLeftAction B W) (_ : LinearModuleCategory B W k)
      (V : DeligneTensorProduct.{v,v+1} k L M W)
      (E : Type (max b (v+1))) (_ : Category.{v} E) (_ : FiniteTensorCategory k E)
      (b : DualModel k B W E)
      (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k)
      (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full),
      TransitiveAction B W ∧ BaseChange B T V ∧ RestrictionModel i V S b.equiv ∧
      IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L ∧
      Extends j S ∧ IsExact j S ∧ HasQuotient S j := by
  let := rightAction T
  let := regularRight T
  let := additive T
  let := linear T
  obtain ⟨F,mon,lin,lim,col,e,_,_,_,⟨j0⟩⟩ := q
  subst_vars
  let := RestrictAction.action F N
  let := RestrictAction.linear_of_endofunctors F
  obtain ⟨W,_,_,_,_,⟨V⟩⟩ := exists_finiteAbelianDeligne.{v,v+1} k L M
  let := (base T V).firstAction F
  let := base_linear T V F
  have change := baseChange T V F
  have tw := change.transitive h.1 (ind.transitive k ex) (il.transitive k el)
  have nw : ∃ w : W, ¬ IsZero w := by
    obtain ⟨x,hx⟩ := l0
    obtain ⟨y,hy⟩ := m0
    obtain ⟨s,_,_⟩ := (LocallyFinite.finite_length (k := k) x).exists_epi_simple hx
    obtain ⟨t,_,_⟩ := (LocallyFinite.finite_length (k := k) y).exists_epi_simple hy
    exact ⟨(V.exteriorSimpleEquiv (s,t)).rep,Simple.not_isZero _⟩
  obtain ⟨E,_,_,b,_⟩ := DualModel.exists_evaluation (ModuleWeight.exact k tw) (tw.indecomposable k) nw
  let := c.monoidal
  let := c.evalAction
  let := b.monoidal
  let := (base T V).secondMonoidal F
  obtain ⟨act,le,j,jm,ja,jt,jf,_,_,res,tr,⟨sl⟩,ed,id',ext,hd⟩ :=
    marked_duality i T V S c m0 l0 el il F j0 ex ind h a b
  exact ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,V,
    E,inferInstance,inferInstance,b,
    act,le,j,jm,ja,jt,jf,tw,change,res,ed,id',ext,hd,hasQuotient S j tr hd sl⟩

include a in
/-- Dualize while retaining the specified module actions. The choices of
the endpoint tensor models are independent of the middle category. -/
theorem dual_of_quotient [i.Full] (m0 : ∃ m : M, ¬ IsZero m) (l0 : ∃ l : L, ¬ IsZero l)
    (ex : IsExactModuleAction A M) (ind : IsIndecomposableModuleCategory k A M)
    (el : IsExactModuleAction C L) (il : IsIndecomposableModuleCategory k C L)
    (h : IsExact i T) (q : HasQuotient T i) :
    letI := c.evalAction
    ∃ (W : Type (v+1)) (_ : Category.{v} W) (_ : Abelian W) (_ : Linear k W)
      (_ : FiniteAbelianCategory k W) (_ : MonoidalLeftAction B W) (_ : LinearModuleCategory B W k)
      (V : DeligneTensorProduct.{v,v+1} k L M W)
      (E : Type (max b (v+1))) (_ : Category.{v} E) (_ : FiniteTensorCategory k E)
      (b : DualModel k B W E)
      (U : Type (v+1)) (_ : Category.{v} U) (_ : Abelian U) (_ : Linear k U)
      (_ : FiniteAbelianCategory k U) (S : DeligneTensorProduct.{v,v+1} k Q L U)
      (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k)
      (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full),
      TransitiveAction B W ∧ BaseChange B T V ∧ RestrictionModel i V S b.equiv ∧
      IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L ∧
      Extends j S ∧ IsExact j S ∧ HasQuotient S j := by
  obtain ⟨U,_,_,_,_,⟨S⟩⟩ := exists_finiteAbelianDeligne.{v,v+1} k Q L
  obtain ⟨W,_,_,_,_,_,_,V,E,_,_,b,t⟩ := dual_on i T a c S m0 l0 ex ind el il h q
  exact ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,V,
    E,inferInstance,inferInstance,b,U,inferInstance,inferInstance,inferInstance,inferInstance,S,t⟩

end CatLib.RelativeSequence
