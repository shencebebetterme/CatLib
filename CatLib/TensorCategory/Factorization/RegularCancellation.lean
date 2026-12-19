/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:50:44 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.RegularPartner
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-! # Cancellation of the regular endpoint in a dual restriction square -/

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
variable {k : Type v} [Field k] {C D : Type*}
    [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (d : DualModel k D D C)

set_option quotPrecheck false
local notation "V" => ModuleFunctor.regularDualEquivalence k C
local notation "J" => firstFactor d

open MonoidallyIsomorphic
private theorem cancel_left {A B W : Type*} [Category* A] [Category* B] [Category* W]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory W]
    (L : A ⥤ B) [L.Monoidal] [L.IsEquivalence] {F G : B ⥤ W} [F.Monoidal] [G.Monoidal]
    (h : MonoidallyIsomorphic (L ⋙ F) (L ⋙ G)) : MonoidallyIsomorphic F G := by
  let e := L.asEquivalence
  let : e.functor.Monoidal := (inferInstance : L.Monoidal)
  let := e.inverseMonoidal
  have u (T : B ⥤ W) [T.Monoidal] : MonoidallyIsomorphic (e.inverse ⋙ L ⋙ T) T :=
    (assoc _ L T).symm.trans (((counit e).whiskerRight T).trans
      ⟨T.leftUnitor,inferInstanceAs T.leftUnitor.hom.IsMonoidal⟩)
  exact (u F).symm.trans ((h.whiskerLeft e.inverse).trans (u G))

local notation "P" => (partner d).equiv.functor

/-- Convert the regular dual square into the square over the actual
right translations, in both directions. -/
theorem partner_square {E W U : Type*} [Category* E] [Category* W] [Category* U]
    [MonoidalCategory E] [MonoidalCategory W] [MonoidalCategory U]
    (j : D ⥤ E) (b : E ⥤ W) (f : Cᴹᵒᵖ ⥤ U) (g : U ⥤ W)
    [j.Monoidal] [b.Monoidal] [f.Monoidal] [g.Monoidal] :
    letI := (partner d).monoidal
    letI : (V).inverse.Monoidal := (V).inverseMonoidal
    MonoidallyIsomorphic (j ⋙ b) (((P) ⋙ (V).inverse ⋙ f) ⋙ g) ↔
      MonoidallyIsomorphic (((J) ⋙ j) ⋙ b) (f ⋙ g) := by
  let := (partner d).monoidal
  let := firstFactor_equivalence d
  let : (V).inverse.Monoidal := (V).inverseMonoidal
  have h : MonoidallyIsomorphic ((J) ⋙ (P) ⋙ (V).inverse) (𝟭 Cᴹᵒᵖ) := partner_cancel d
  have m : MonoidallyIsomorphic ((𝟭 Cᴹᵒᵖ) ⋙ f ⋙ g) (f ⋙ g) :=
    ⟨(f ⋙ g).leftUnitor,inferInstanceAs (f ⋙ g).leftUnitor.hom.IsMonoidal⟩
  have t : MonoidallyIsomorphic ((J) ⋙ ((P) ⋙ (V).inverse ⋙ f) ⋙ g) (f ⋙ g) := by
    refine (assoc _ _ _).symm.trans ?_
    refine MonoidallyIsomorphic.trans ?_ ((assoc _ f g).trans ((h.whiskerRight _).trans m))
    exact (((assoc (P) _ f).symm.whiskerLeft (J)).trans (assoc _ _ f).symm).whiskerRight g
  constructor
  · intro e
    exact (assoc _ _ _).trans ((e.whiskerLeft (J)).trans t)
  · intro e
    exact cancel_left (J) ((assoc _ _ _).symm.trans (e.trans t.symm))

end CatLib.FiniteFactorization
