/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:08:16 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ReverseEmbedding
public import CatLib.TensorCategory.Module.PullbackMark
public import CatLib.TensorCategory.RelativeSequence.QuotientFunctor

/-! # Exactness of the reverse extension on a fixed Deligne product -/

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

variable {E : Type (v+1)} [Category.{v} E] [FiniteTensorCategory k E]
    (b : letI := x.action; letI := x.linear; DualModel k X.middle W E)
    (i : D ⥤ E) [i.Monoidal]
    (e : letI := x.action; letI := x.linear; letI := x.orbit
         i ⋙ b.equiv.functor ≅ a.equiv.functor ⋙ ExtensionLift.lift X.first
           (markedSlice (T := S) (i := X.first) x.marking))
    [em : letI := x.action; letI := x.linear; letI := x.orbit
          letI := a.monoidal; letI := b.monoidal; e.hom.IsMonoidal]

local notation "F" => b.equiv.functor ⋙ (R)

include e em in
theorem Induced.reverse_extension (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m) :
    letI := a.evalAction
    ∃ Z : Extension D S, x.Represents a Z ∧ Z.middle = E := by
  let := x.action
  let := x.linear
  let := x.orbit
  let := a.monoidal
  let := b.monoidal
  let := a.evalAction
  let := a.evalLinear (ModuleWeight.exact k ta)
  let := rightAction S
  let := additive S
  let := ExteriorRight.linear S
  obtain ⟨ia,it,ifull⟩ := x.embedding a b i e ta nz
  obtain ⟨l,hl⟩ := x.kernel_mark a b i e
  obtain ⟨y,hy⟩ := pull_mark (K) x.right k b.equiv.functor i (J) l
  let bl := b.evalLinear (ModuleWeight.exact k x.transitive)
  let : (F).Linear k := by
    let := b.linear
    constructor
    intro X Y g r
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    change (b.equiv.functor.map (r • g)).unmop.hom.hom =
      (r • b.equiv.functor.map g).unmop.hom.hom
    rw [Functor.map_smul]
  let : PreservesFiniteColimits (F) := by
    let := b.evalAction
    let : PreservesFiniteColimits ((F) ⋙ restriction S) := (functor_exact (B := E) S).2.1
    exact preservesFiniteColimits_of_reflects_of_preserves _ (restriction S)
  let := RestrictAction.action (F) W
  let := RestrictAction.linear_of_endofunctors (F)
  have ext := (canonical S i (F) y).2.extends_action
  have td := a.evalTransitive ta
  have te : TransitiveAction E W := b.evalTransitive x.transitive
  have sur : Surjective E S := by
    apply surjective_of_slice i S _ td te nz
    let := RestrictAction.action i W
    let := y
    intro d
    exact ⟨NatIso.ofComponents (fun m => μₗIso (J) d m) (fun g => μₗ_naturality_right (J) d g)⟩
  have dom : IsDominant (F) := by
    apply (dominant_iff (F) (ExteriorRight.restriction S)).mp
    intro Y
    obtain ⟨X,p,ep⟩ := sur Y
    exact ⟨X,_,𝟙 _,p,inferInstance,ep⟩
  have ex : IsExact i S := by
    refine ⟨sur,(ext.dimension td te nz).2.mpr ?_⟩
    let := RingCategory.simpleUnit (C := C) k
    have nw : ∃ n : W, ¬ IsZero n := by
      obtain ⟨m,hm⟩ := nz
      exact ⟨_,slice_nonzero (T := S) hm⟩
    rw [a.dimension ta nz,c.dimension (regular_transitive k) ⟨𝟙_ C,Simple.not_isZero _⟩,
      b.dimension x.transitive nw,X.exact.dimension_product]
  let Z : Extension D S := {
    middle := E
    inclusion := i
    quotient := (F)
    linear := inferInstance
    dominant := dom
    marking := y
    exact := ex }
  refine ⟨Z,⟨b,e,Iso.refl _,em,?_,?_⟩,rfl⟩
  · exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 (F)))
  · intro d m
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    exact ((hy d m).trans (hl d m)).symm

end CatLib.FiniteFactorization
