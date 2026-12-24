/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:31:16 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.TwistedUnit
public import CatLib.TensorCategory.DavydovYetter.RelativeExt
public import CatLib.Models.FiniteGroupRepresentations.IdentityAutomorphisms
public import CatLib.Models.FiniteGroupRepresentations.FiniteTensor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # A noncommuting test for the order in FGS Proposition 4.15

Use the tensor functor forgetting a finite group action. Its tensor
automorphisms act on every representation, including the regular one.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

namespace GroupExample
open CatLib.FiniteGroupRepresentations
open scoped CatLib.FiniteGroupRepresentations CatLib.FiniteVectorSpaces
set_option maxRecDepth 4096

universe u
variable (k : Type u) [Field k] {G : Type u} [Group G]

/-- Every group element acts by a tensor automorphism of the forgetful functor. -/
def operatorIso (s : G) : (Action.forget (FGModuleCat.{u} k) G) ≅ (Action.forget (FGModuleCat.{u} k) G) :=
  NatIso.ofComponents (fun X => TannakaDuality.FiniteGroup.equivApp s X)
    (fun f => (f.comm s).symm)

instance operator_monoidal (s : G) : (operatorIso k s).hom.IsMonoidal where
  unit := by
    change 𝟙 _ ≫ operator (𝟙_ (FDRep k G)) s = 𝟙 _
    rw [id_comp]
    rfl
  tensor X Y := by
    change 𝟙 _ ≫ operator (X ⊗ Y) s = (operator X s ⊗ₘ operator Y s) ≫ 𝟙 _
    rw [id_comp, comp_id]
    rfl

variable [Finite G]

theorem operators_commute_iff (s t : G) :
    (operatorIso k s).hom ≫ (operatorIso k t).hom =
      (operatorIso k t).hom ≫ (operatorIso k s).hom ↔ s * t = t * s := by
  constructor
  · intro h
    apply operator_injective k
    intro X
    rw [op_mul, op_mul]
    exact congr_app h.symm X
  · intro h
    exact NatTrans.ext (funext fun X => show
      operator X s ≫ operator X t = operator X t ≫ operator X s by
        rw [← op_mul, ← op_mul, h])

/-- A centralizer exists for this functor over every field. -/
def centralizer (G : Type u) [Group G] [Finite G] :
    HopfDouble.Relative (Action.forget (FGModuleCat.{u} k) G) :=
  let := finiteAbelianCategory k G
  HopfDouble.finiteRelative k _

variable (p : HopfDouble.Relative (Action.forget (FGModuleCat.{u} k) G))

/-- Exact commutation criterion at the identity cochain for a pair of group elements. -/
theorem formula_iff (s t : G) :
    orderAt (operatorIso k s) k p (operatorIso k t).hom ↔ s * t = t * s :=
  (scalarAction_twisted_iff (operatorIso k s) k p (operatorIso k t).hom).trans
    (operators_commute_iff k s t)

/-- A nonabelian finite group gives a failure for any centralizer. -/
theorem not_scalarOrder (s t : G) (h : s * t ≠ t * s) : ¬ scalarOrder k p :=
  fun h' => h ((formula_iff k p s t).mp
    (orderAt_of_scalarOrder (operatorIso k s) k p (operatorIso k t).hom h'))

/-- The two transpositions in the symmetric group on three letters give
a counterexample over every field. Both categories are finite tensor
categories and the forgetful tensor functor preserves finite limits and
colimits. -/
theorem symmetric_three (K : Type) [Field K] :
    ¬ scalarOrder K (centralizer K (Equiv.Perm (Fin 3))) := by
  apply not_scalarOrder K _ (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
  intro h
  have he := DFunLike.congr_fun h 0
  change (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2 0) =
    Equiv.swap 1 2 (Equiv.swap (0 : Fin 3) 1 0) at he
  simp [Equiv.swap_apply_def] at he

end GroupExample

end CatLib.DavydovYetter.Bar
