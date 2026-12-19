/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:48:14 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.InducedRestriction
public import CatLib.TensorCategory.Module.InducedExtension
public import CatLib.TensorCategory.RelativeSequence.RightComparison

/-! # Comparing actions of an exact factorization -/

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
open RelativeSequence
variable {k : Type v} [Field k] [IsAlgClosed k] {A C M Q : Type*} {B W : Type (v+1)}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M]
    [Category.{v} Q] [Category.{v} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [FiniteTensorCategory k Q]
    [Abelian M] [Linear k M] [Abelian W] [Linear k W]
    [MonoidalLeftAction A M] [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]
    (h : Exact (k := k) j i)
    (c : DualModel k C C Q)
    (S : DeligneTensorProduct.{v,v+1} k Q M W)
    (I : letI := RestrictAction.action i W; RightExactModuleFunctor A M W k)

set_option quotPrecheck false
local notation "J" => ExtensionLift.underlying i I
local notation "R" => InducedModule.paired i I
local notation "U" => c.base.functor ⋙ j
local notation "K" => firstFactor c ⋙ j

include h in
theorem Exact.free_regular :
    letI := RestrictAction.right i B
    FreeBalanced.Free.{v,v+1} k A (K) := by
  let := RestrictAction.right i B
  let : (unmopEquiv Q).functor.Linear k := inferInstanceAs ((unmopFunctor Q).Linear k)
  let e : A ≌ A := CategoryTheory.Equivalence.refl
  let : e.functor.Linear k := inferInstanceAs ((𝟭 A).Linear k)
  exact ⟨(h.free_right c).prod.ofEquivalences e (unmopEquiv Q),⟨Iso.refl _⟩⟩

variable {P : Type (v+1)} [Category.{v} P] [Abelian P] [Linear k P]
    [MonoidalLeftAction B P] [LinearModuleCategory B P k]
    (I' : letI := RestrictAction.action i P; RightExactModuleFunctor A M P k)
    (H : W ⥤ P)
    (d : letI := RestrictAction.action (firstFactor c ⋙ j) W
         letI := RestrictAction.action (firstFactor c ⋙ j) P
         H.LeftLinear Qᴹᵒᵖ)
    (w : ExtensionLift.underlying i I ⋙ H ≅ ExtensionLift.underlying i I')

include h d w in
/-- The specified comparison on the free factor extends to the whole
action, preserving the marked comparison on the other factor. -/
theorem Exact.compare_actions
    (p : letI := RestrictAction.action (K) W
         FreeModulePresentation.pair Qᴹᵒᵖ (J) ≅ ((unmopFunctor Q).prod (𝟭 M)) ⋙ S.tensor.obj)
    (r : rightExactLinear k W P H) :
    ∃ _ : H.LeftLinear B,
      (letI := RestrictAction.action (K) W
       letI := RestrictAction.action (K) P
       letI := d
       ∀ X n, μₗ H ((K).obj X) n = μₗ H X n) ∧
      ∀ a m, (μₗ H (i.obj a) ((J).obj m) ≫ H.map (InducedModule.constraint i I a m).hom) ≫
          w.hom.app (a ⊙ₗ m) = i.obj a ⊴ₗ w.hom.app m ≫ (InducedModule.constraint i I' a m).hom := by
  let := RestrictAction.action (K) W
  let : (unmopEquiv Q).functor.Linear k := inferInstanceAs ((unmopFunctor Q).Linear k)
  let e : M ≌ M := CategoryTheory.Equivalence.refl
  let : e.functor.Linear k := inferInstanceAs ((𝟭 M).Linear k)
  exact InducedModule.extend_lineator i I I' H (K) d w (h.free_regular c) r
    (right_rex (k := k) (i := i)) (h.induced_universal c S I p)
    ⟨S.ofEquivalences (unmopEquiv Q) e,⟨p.symm⟩⟩

end CatLib.FiniteFactorization
