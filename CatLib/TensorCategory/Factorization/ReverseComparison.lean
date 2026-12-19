/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:59:29 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ReverseDiagram
public import CatLib.TensorCategory.Module.CompareSequence

/-! # Invariance of the marked reverse sequence -/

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
variable {k : Type v} [Field k] {A C M Q : Type*} {W : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M]
    [Category.{v} Q] [Category.{v} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C] [FiniteTensorCategory k Q]
    [Abelian M] [Linear k M] [Abelian W] [Linear k W]
    [MonoidalLeftAction A M]
    (X : Diagram k C A) (c : DualModel k C C Q)
    (S : DeligneTensorProduct.{v,v+1} k Q M W)
set_option quotPrecheck false
local notation "J" => slice S
local notation "K" => firstFactor c ⋙ X.second

variable [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k W]
    [LinearModuleCategory A M k]
    {D : Type*} [Category.{v} D] [FiniteTensorCategory k D] (a : DualModel k A M D)

local notation "Z₀" => rightAction S
local notation "L₀" => a.equiv.functor
variable {X c S} (x : Induced X c S)
local notation "I" => markedSlice (T := S) (i := X.first) x.marking
local notation "L" => ExtensionLift.lift X.first (I)
local notation "R" => pull (K) x.right k
local notation "λ₀" => ExtensionLift.atSlice X.first (I)

variable {Y : Diagram k C A} (y : Induced Y c S)
local notation "I'" => markedSlice (T := S) (i := Y.first) y.marking
local notation "L'" => ExtensionLift.lift Y.first (I')
local notation "K'" => firstFactor c ⋙ Y.second
local notation "R'" => pull (K') y.right k
local notation "λ₁" => ExtensionLift.atSlice Y.first (I')

omit [FiniteAbelianCategory k M] in
/-- Any two reverse extensions obtained from equivalent diagrams
are equivalent as marked extensions. -/
theorem Induced.Represents.compare
    {Z Z' : letI := a.evalAction; Extension D S}
    (h : X.Equivalent Y) (r : x.Represents a Z) (r' : y.Represents a Z') :
    letI := a.evalAction
    Z'.Equivalent Z := by
  let := a.evalAction
  let := a.monoidal
  let := rightAction S
  let := x.action
  let := x.linear
  let := x.orbit
  let := y.action
  let := y.linear
  let := y.orbit
  obtain ⟨H,hm,hl,he,p,q,pm,qm⟩ := h
  obtain ⟨z,hz,hy⟩ := x.compare y H p q
  obtain ⟨b,e,f,em,fm,sq⟩ := r
  obtain ⟨b',e',f',em',fm',sq'⟩ := r'
  let := b.monoidal
  let := b'.monoidal
  let := b.linear
  let := b'.linear
  let : b.equiv.inverse.Monoidal := b.equiv.inverseMonoidal
  let U := pull H z k
  let : U.IsEquivalence := pull_equivalence H z k
  have ul : U.Linear k := by
    constructor
    intro P Q' g w
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    rfl
  obtain ⟨d,dm,ds⟩ := ExtensionLift.marked_square H z X.first Y.first p (J)
    x.marking y.marking (S.tensor.property.2 _) hz x.orbit y.orbit
  let u : ((L₀) ⋙ (L')) ⋙ U ≅ (L₀) ⋙ (L) :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (L₀) d
  let : u.hom.IsMonoidal := by
    simp only [u,Iso.trans_hom,Functor.isoWhiskerLeft_hom]
    infer_instance
  let g : (K) ⋙ H ≅ (K') := Functor.isoWhiskerLeft (firstFactor c) q
  let v := pull_square H z k (K) (K') g x.right y.right hy
  let : v.hom.IsMonoidal := pull_square_monoidal H z k (K) (K') g x.right y.right hy
  obtain ⟨i,t,im,tm,eq⟩ := ExtensionLift.compare_sequence b'.equiv b.equiv
    Z'.inclusion Z.inclusion ((L₀) ⋙ (L')) ((L₀) ⋙ (L)) U e' e u
    Z'.quotient Z.quotient (R') (R) f' f v
  refine ⟨(b'.equiv.functor ⋙ U) ⋙ b.equiv.inverse,inferInstance,inferInstance,inferInstance,
    i,t,im,tm,?_⟩
  intro l m
  rw [← sq,← sq']
  have w := congrArg (fun r => r.unmop.hom.hom.app ((J).obj m)) (eq l)
  change _ ≫ _ ≫ _ ≫ _ = _ ≫ _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
    (d.hom.app ((L₀).obj l)).unmop.hom.hom.app ((J).obj m) at w
  rw [Category.id_comp,Category.id_comp] at w
  have w' := congrArg (fun r => r ≫ (λ₀ ((L₀).obj l) m).hom) w
  simp only [Category.assoc] at w'
  erw [ds ((L₀).obj l) m] at w'
  exact w'

end CatLib.FiniteFactorization
