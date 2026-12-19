/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:26:01 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.DualModel

/-! # Dual exact sequences relative to module categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
variable {L W : Type*} [Category.{v} L] [Category.{v} W]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    {V : DeligneTensorProduct.{v,max (v+1) l} k L M W}
variable {D E Q U : Type*}
    [Category.{v} D] [Category.{v} E] [Category.{v} Q] [Category.{v} U]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E] [FiniteTensorCategory k Q]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    [MonoidalLeftAction D L] [LinearModuleCategory D L k]
    [MonoidalLeftAction E U] [LinearModuleCategory E U k]
    {j : D ⥤ E} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    {S : DeligneTensorProduct.{v,max (v+1) l} k Q L U}
open MonoidalOpposite

/-- Dual exactness once the induced arrow is known to be full. -/
theorem dual_exact_of_full [i.Full] [j.Full] (h : IsExact i T) (e : Extends i T)
    (ta : TransitiveAction A M) (tc : TransitiveAction C L)
    (m : ∃ x : M, ¬ IsZero x) (l : ∃ x : L, ¬ IsZero x)
    (a : DualModel k A M Q) (b : DualModel k B W E) (c : DualModel k C L D)
    (change : BaseChange B T V)
    (eval : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x))
    (res : RestrictionModel i V S b.equiv)
    (e' : Extends j S)
    (lin : letI := RestrictAction.action j U; (slice S).LeftLinear D) :
    j.Full ∧ IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L ∧
      IsExact j S := by
  have tw := change.transitive h.1 ta tc
  have ew := ModuleWeight.exact k tw
  have td := c.transitive (ModuleWeight.exact k tc) eval
  have tu := res.transitive e' (ModuleWeight.exact k ta) ew
  refine ⟨inferInstance,ModuleWeight.exact k td,td.indecomposable k,
    surjective j S lin td tu l,(e'.dimension td tu l).2.mpr ?_⟩
  have nw : ∃ x : W, ¬ IsZero x := by
    obtain ⟨x,hx⟩ := l
    obtain ⟨y,hy⟩ := m
    obtain ⟨s,_,_⟩ := (LocallyFinite.finite_length (k := k) x).exists_epi_simple hx
    obtain ⟨t,_,_⟩ := (LocallyFinite.finite_length (k := k) y).exists_epi_simple hy
    exact ⟨(V.exteriorSimpleEquiv (s,t)).rep,Simple.not_isZero _⟩
  rw [b.dimension tw nw,c.dimension tc l,a.dimension ta m,
    (e.dimension ta (e.transitive h.1 ta) m).2.mp h.2,mul_comm]

/-- Etingof–Gelaki, Theorem 4.1. In tensor models of the three duals,
with the evaluation and restriction comparisons of (8), dualization
preserves exactness. In particular fullness and surjectivity on the dual
side are conclusions. -/
theorem dual_exact [i.Full] (h : IsExact i T) (e : Extends i T)
    (ta : TransitiveAction A M) (tc : TransitiveAction C L)
    (m : ∃ x : M, ¬ IsZero x) (l : ∃ x : L, ¬ IsZero x)
    (a : DualModel k A M Q) (b : DualModel k B W E) (c : DualModel k C L D)
    (change : BaseChange B T V)
    (eval : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x))
    (emb : EmbeddingModel j S c.equiv) (res : RestrictionModel i V S b.equiv)
    (e' : Extends j S)
    (lin : letI := RestrictAction.action j U; (slice S).LeftLinear D) :
    j.Full ∧ IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L ∧
      IsExact j S := by
  let := emb.full l
  exact dual_exact_of_full h e ta tc m l a b c change eval res e' lin

end RelativeSequence
end CatLib
