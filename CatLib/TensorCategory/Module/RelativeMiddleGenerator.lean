/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:21:28 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeMiddle
public import CatLib.TensorCategory.Module.RelativeDeligneCover
public import CatLib.TensorCategory.Module.BlockMoritaIdeals
public import CatLib.CategoryTheory.Abelian.ProjectiveValues
public import CatLib.CategoryTheory.Abelian.DeligneGenerator
public import CatLib.TensorCategory.Module.ExactModuleConverse
public import Mathlib.CategoryTheory.Abelian.Projective.Basic

/-! # Generation by inserting a nonzero object

Over an indecomposable finite multitensor category an arbitrary nonzero
object can be inserted between projective generators of the two module
categories and the result still generates. Vanishing against an object
of the relative product defines a Serre tensor ideal in the acting category.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000
universe v u w z
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalRightAction C M] [LinearModuleCategory Cᴹᵒᵖ M k]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] {P : Type (max v z)} [Category.{v} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,max v z} (C := C) (M := M) (N := N) (P := P) k)
    {m : M} {n : N} (hm : IsSeparator m) (hn : IsSeparator n)

local notation "B" => T.tensor.obj
local notation "b" x:max y:max => T.tensor.obj.toFunctor.obj (x,y)

include hm hn in
omit [FiniteAbelianCategory k M] in
/-- The test on two generators extends to all pairs with a fixed insertion. -/
theorem middle_vanish {X : C} {Z : P} (h : ∀ f : b (m ⊙ᵣ X) n ⟶ Z, f = 0)
    (p : M) (q : N) (f : b (p ⊙ᵣ X) q ⟶ Z) : f = 0 := by
  let R := actionLeft M (mop X)
  let : PreservesFiniteColimits R := (actionLeft_exact (M := M) (mop X)).2
  let F := (B).first n
  let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.tensor.property.1 n).1
  let : F.Linear k := (T.tensor.property.1 n).2
  let : PreservesFiniteColimits F := (T.tensor.property.1 n).1
  have a := DeligneTensorProduct.hom_eq_zero_of_separator (k := k) (R ⋙ F) hm h p
  let G := (B).second (p ⊙ᵣ X)
  let : G.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.tensor.property.2 _).1
  let : G.Linear k := (T.tensor.property.2 _).2
  let : PreservesFiniteColimits G := (T.tensor.property.2 _).1
  exact DeligneTensorProduct.hom_eq_zero_of_separator (k := k) G hn a q f

include hm hn in
theorem middle_ideal [Projective m] [Projective n] (Z : P) :
    IsSerreTensorIdeal (noHomFrom (T.middle m n).obj Z) where
  toIsSerreClass := by
    let := T.middle_leftExact m n
    let : PreservesFiniteColimits (T.middle m n).obj := (T.middle m n).property.1
    let : (T.middle m n).obj.Additive :=
      rightExactFunctor_le_additiveFunctor _ _ _ (T.middle m n).property.1
    exact noHomFrom.isSerreClass _ (T.projective_middle_obj m n) Z
  tensor_left Y X h f := by
    let i := ((B).first n).mapIso (αᵣ m Y X)
    apply (cancel_epi i.inv).mp
    exact (T.middle_vanish hm hn (X := X) h (m ⊙ᵣ Y) n (i.inv ≫ f)).trans comp_zero.symm
  tensor_right X Y h f := by
    let i := ((B).balance (m ⊙ᵣ X) Y n).symm ≪≫
      (((B).first n).mapIso (αᵣ m X Y)).symm
    apply (cancel_epi i.hom).mp
    exact (T.middle_vanish hm hn (X := X) h m (Y ⊙ₗ n) (i.hom ≫ f)).trans comp_zero.symm

include hm hn in
private theorem middle_unit_detection {Z : P} (h : ∀ f : b (m ⊙ᵣ (𝟙_ C)) n ⟶ Z, f = 0) :
    IsZero Z := by
  obtain ⟨p, cover⟩ := T.exists_pure_cover
  obtain ⟨q, f, epi⟩ := cover Z
  let i := ((B).first q).mapIso (ρᵣ[C] p)
  have eq := T.middle_vanish hm hn (X := 𝟙_ C) (Z := Z) h p q (i.hom ≫ f)
  exact (IsZero.iff_id_eq_zero _).mpr ((cancel_epi (i.hom ≫ f)).mp (by
    rw [eq, zero_comp, zero_comp]))

include hm hn in
/-- A nonzero middle object between projective separators detects nonzero objects. -/
theorem middle_detection (hc : IsIndecomposableMultitensorCategory C) [Projective m] [Projective n]
    {X : C} (hX : ¬ IsZero X) {Z : P} (h : ∀ f : (T.middle m n).obj.obj X ⟶ Z, f = 0) :
    IsZero Z := by
  have t := T.middle_ideal hm hn Z
  have hall := (t.zero_or_all k hc).resolve_left (fun z => hX (z X h))
  exact T.middle_unit_detection hm hn (hall _)

/-- For a projective object it suffices to test generation on zero objects. -/
theorem _root_.CatLib.isSeparator_of_detects_zero {A : Type*} [Category* A] [Abelian A]
    (G : A) [p : Projective G] (h : ∀ Z : A, (∀ f : G ⟶ Z, f = 0) → IsZero Z) :
    IsSeparator G := by
  let := (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyonedaObj G).mp p
  rw [isSeparator_iff_faithful_preadditiveCoyonedaObj]
  apply faithful_of_detects_zero
  intro Z hz
  apply h
  have sub := ModuleCat.isZero_iff_subsingleton.mp hz
  exact fun f => sub.elim f 0

include hm hn in
/-- Exterior products of projective generators generate. -/
theorem pair_separator [Projective m] [Projective n] : IsSeparator (b m n) := by
  let : Projective (b m n) := T.projective_tensor m n
  apply isSeparator_of_detects_zero
  intro Z h
  apply T.middle_unit_detection hm hn
  intro g
  apply (cancel_epi (((B).first n).mapIso (ρᵣ[C] m)).inv).mp
  exact (h _).trans comp_zero.symm

include hm hn in
/-- A natural transformation out of the middle insertion detects right
exact functors including non-exact ones. -/
theorem middle_rex_detection [IsAlgClosed k] (hc : IsIndecomposableMultitensorCategory C)
    [Projective m] [Projective n] (G : C ⥤ P) [G.Linear k] [PreservesFiniteColimits G]
    (h : ∀ a : (T.middle m n).obj ⟶ G, a = 0) (X : C) : IsZero (G.obj X) := by
  let := T.middle_leftExact m n
  let : PreservesFiniteColimits (T.middle m n).obj := (T.middle m n).property.1
  let : (T.middle m n).obj.Linear k := (T.middle m n).property.2
  exact ProjectiveEvaluation.isZero_of_no_map k (T.middle m n).obj G
    (T.projective_middle_obj m n)
    (fun S s _ => T.middle_detection hm hn hc (Simple.not_isZero S)) h X

end CatLib.RelativeDeligneTensorProduct
