/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-20 00:02:28 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.RecoverExtension
public import CatLib.TensorCategory.RelativeSequence.TransposeLiftAlong
public import CatLib.TensorCategory.RelativeSequence.RecoverTranslations

/-! # Recovering the factorization from a reverse extension -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
open RelativeSequence.ExteriorRight
attribute [local instance] reverseAbelian
set_option backward.isDefEq.respectTransparency false
open RelativeSequence IdentityLineator
variable {k : Type v} [Field k] [IsAlgClosed k] {A C M Q D : Type*} {W : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M]
    [Category.{v} Q] [Category.{v} W] [Category.{v} D]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]
    [FiniteTensorCategory k Q] [FiniteTensorCategory k D]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    (X : Diagram k C A) (c : DualModel k C C Q)
    (S : DeligneTensorProduct.{v,v+1} k Q M W)
    (a : DualModel k A M D)
    (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)
set_option quotPrecheck false
local notation "J" => slice S
local notation "K" => firstFactor c ⋙ X.second
local notation "V" => ModuleFunctor.regularDualEquivalence k Q
local notation "ea" => ModuleWeight.exact k ta
local notation "a'" => a.transpose (ea) nz

/-- Factorizing a reverse extension recovers both given embeddings
up to monoidal isomorphism. The middle dual model is transported
along the given quotient comparison. -/
theorem Diagram.IsReverse.recover {Y : letI := a.evalAction; Extension D S}
    (h : X.IsReverse c S a Y) :
    letI := a.evalAction
    letI := a.evalLinear (ea)
    Y.IsForward (a') (partner c) X := by
  let := a.evalAction
  let := a.evalLinear (ea)
  let := rightAction S
  let := additive S
  let := ExteriorRight.linear S
  let := Y.linear
  let := RestrictAction.action Y.quotient W
  let := RestrictAction.linear_of_endofunctors Y.quotient
  let := a.monoidal
  let := (partner c).monoidal
  let := (a').monoidal
  let : (V).inverse.Monoidal := (V).inverseMonoidal
  obtain ⟨x,hx⟩ := h
  let := x.action
  let := x.linear
  let := x.orbit
  obtain ⟨b,e,f,em,fm,sq⟩ := hx
  let := b.monoidal
  have nb : ∃ w : W, ¬ IsZero w := by
    obtain ⟨m,hm⟩ := nz
    exact ⟨_,slice_nonzero (T := S) hm⟩
  obtain ⟨z,hz⟩ := quotient_lineator b (K) x.right Y.quotient f
  let B := b.transposeAlong z nb
  let := B.monoidal
  have o := Y.slice_equivalence (a.evalTransitive ta) nz
  obtain ⟨p,pm⟩ := recover_translations b (K) x.right Y.quotient f z hz nb
  obtain ⟨t,tm⟩ := (partner_square c X.second B.equiv.functor (doubleDualAction k Qᴹᵒᵖ W)
    (dualTensorFunctor k Y.quotient W)).mpr ⟨p,pm⟩
  obtain ⟨y,hy⟩ := x.kernel_mark a b Y.inclusion e
  have u := ExtensionLift.interchange_of_lift a b X.first Y.inclusion (J) x.marking y
    (S.tensor.property.2 _) (o := x.orbit) e hy
  suffices ∃ v : X.first ⋙ B.equiv.functor ≅ (a').equiv.functor ⋙
      (letI := o; ExtensionLift.lift Y.inclusion (markedSlice (i := Y.inclusion) (T := S) Y.marking)),
      letI := o; v.hom.IsMonoidal by
    obtain ⟨v,vm⟩ := this
    exact ⟨B,o,v,t,vm,tm⟩
  have l := ExtensionLift.transpose_lift_along a b (ea) nz nb X.first Y.inclusion (J)
    x.marking y z Y.marking (S.tensor.property.2 _) u
  let := o
  refine (l ?_ o).elim fun v hv => ⟨v,hv.1⟩
  intro d m
  rw [hz,hy]
  change (f.inv.app (Y.inclusion.obj d)).unmop.hom.hom.app ((J).obj m) ≫
    (Y.constraint d m).hom = _
  rw [← sq]
  let H := unmopFunctor _ ⋙ (rightExactModuleFunctor Qᴹᵒᵖ W W k).ι ⋙
    ModuleFunctor.forget ⋙ (CategoryTheory.evaluation W W).obj ((J).obj m)
  exact (H.mapIso (f.app (Y.inclusion.obj d))).inv_hom_id_assoc _

/-- Forward factorization after the reverse construction returns the
original class of factorizations. -/
theorem alpha_beta :
    letI := a.evalAction
    letI := a.evalLinear (ea)
    Function.LeftInverse (Extension.alpha S (a') (partner c) (a.evalTransitive ta) nz)
      (beta c S a ta nz) := by
  let := a.evalAction
  let := a.evalLinear (ea)
  intro Z
  induction Z using Quot.ind with
  | _ Y =>
    obtain ⟨P,h⟩ := Y.exists_reverse c S a ta nz
    rw [beta_eq Y c S a ta nz h]
    exact Extension.alpha_eq (a') (partner c) P (a.evalTransitive ta) nz
      (Diagram.IsReverse.recover Y c S a ta nz h)

theorem betaAt_injective [t : MonoidalLeftAction D M] (h : a.evalAction = t) :
    Function.Injective (betaAt a c S ta nz h) := by
  subst t
  let := a.evalAction
  let := a.evalLinear (ea)
  exact (alpha_beta c S a ta nz).injective

end CatLib.FiniteFactorization
