/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:27:33 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneMultilinear
public import CatLib.CategoryTheory.Abelian.RightExactFunctorSums
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-! # Extending a four-variable functor to two Deligne products

Extend the second pair, then the first. Separate right exactness of the
extension in the other argument follows because finite colimits of right
exact linear functors are computed pointwise. This implements regrouping
on arbitrary objects in EGNO Proposition 4.6.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Functor Limits
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k]
    {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    (T : DeligneTensorProduct.{v,u} k C D P)

local notation "J" => T.tensor.obj
local notation "rex" => rightExactLinear k P A
local notation "bil" => rightExactBilinear k C D A

section Parameter
variable {X : Type*} [Category* X]

/-- Lift a family of bilinear functors, retaining functoriality in the parameter. -/
def liftParam (F : X ⥤ C × D ⥤ A) (h : ∀ x, bil (F.obj x)) : X ⥤ P ⥤ A :=
  (bil).lift F h ⋙ T.equivalence.inverse ⋙ (rex).ι

theorem liftParam_rex (F : X ⥤ C × D ⥤ A) (h : ∀ x, bil (F.obj x)) (x : X) :
    rex ((T.liftParam F h).obj x) :=
  (T.lift (A := A) ⟨F.obj x,h x⟩).property

/-- The comparison is natural in the additional variable as well as in both inputs. -/
def liftParamIso (F : X ⥤ C × D ⥤ A) (h : ∀ x, bil (F.obj x)) :
    T.liftParam F h ⋙
      (whiskeringLeft (C × D) P A).obj (J) ≅ F := by
  refine NatIso.ofComponents (fun x => T.liftIso ⟨F.obj x,h x⟩) ?_
  intro x y f
  exact congrArg InducedCategory.Hom.hom (T.equivalence.counitIso.hom.naturality
    ((bil).lift F h |>.map f))

/-- A right exact linear family is separately right exact and linear if
this holds after restricting the first argument to exterior products. -/
theorem rex_parameter [Abelian X] [Linear k X] (F : X ⥤ P ⥤ A)
    (h : ∀ x, rex (F.obj x)) (pure : ∀ z, rightExactLinear k X A (F.flip.obj ((J).obj z)))
    (p : P) : rightExactLinear k X A (F.flip.obj p) := by
  let K := (rex).lift F h
  let R := deligneRestriction k A T.tensor
  let : R.IsEquivalence := T.universal A
  have : PreservesFiniteColimits (K ⋙ R ⋙ (bil).ι) :=
    preservesFiniteColimits_of_evaluation _ fun z => (pure z).1
  have : PreservesFiniteColimits K :=
    preservesFiniteColimits_of_reflects_of_preserves K (R ⋙ (bil).ι)
  have : PreservesFiniteColimits (rex).ι := ⟨fun _ _ _ => inferInstance⟩
  refine ⟨inferInstanceAs (PreservesFiniteColimits (K ⋙ (rex).ι ⋙ (evaluation P A).obj p)), ?_⟩
  constructor
  intro x y f r
  have e : F.map (r • f) = r • F.map f := by
    apply T.hom_ext (h x) (h y)
    intro z
    exact (pure z).2.map_smul f r
  exact NatTrans.congr_app e p

/-- Lift linearity and right exactness in a parameter through the Deligne extension. -/
theorem liftParam_rex_flip [Abelian X] [Linear k X]
    (F : X ⥤ C × D ⥤ A) (h : ∀ x, bil (F.obj x))
    (h' : ∀ z, rightExactLinear k X A (F.flip.obj z)) (p : P) :
    rightExactLinear k X A ((T.liftParam F h).flip.obj p) := by
  apply T.rex_parameter _ (T.liftParam_rex F h)
  intro z
  exact rightExactLinear_of_iso (h' z)
    ((flipFunctor _ _ _).mapIso (T.liftParamIso F h).symm |>.app z)

end Parameter

variable (F : C × D ⥤ C × D ⥤ A) (h : ∀ x, rightExactBilinear k C D A (F.obj x))
    (h' : ∀ y, rightExactBilinear k C D A (F.flip.obj y))

include h' in
/-- After lifting the second pair, the first pair remains separately right exact. -/
theorem liftParam_bilinear (p : P) : bil ((T.liftParam F h).flip.obj p) :=
  ⟨fun y => T.liftParam_rex_flip (Prod.sectL C y ⋙ F) (fun x => h (x,y))
      (fun z => (h' z).1 y) p,
   fun x => T.liftParam_rex_flip (Prod.sectR x D ⋙ F) (fun y => h (x,y))
      (fun z => (h' z).2 x) p⟩

/-- The extension in both pairs, with values on arbitrary objects of P. -/
def liftPair : P ⥤ P ⥤ A :=
  (T.liftParam (T.liftParam F h).flip (T.liftParam_bilinear F h h')).flip

theorem liftPair_bilinear : IsRightExactBilinear (k := k) (T.liftPair F h h') :=
  ⟨T.liftParam_rex_flip _ _ (T.liftParam_rex F h), T.liftParam_rex _ _⟩

/-- Restricting to the two exterior products recovers the original functor. -/
def liftPairIso : T.restrict₂ (T.liftPair F h h') ≅ F :=
  isoWhiskerRight ((flipFunctor _ _ _).mapIso
    (T.liftParamIso (T.liftParam F h).flip (T.liftParam_bilinear F h h')))
    ((whiskeringLeft _ _ A).obj (J)) ≪≫ T.liftParamIso F h

end CatLib.DeligneTensorProduct
