/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:06:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorWhiskering
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Operators on the internal Hom object

For `W = ᘁU ⊗ V`, evaluation `U ⊗ W ⟶ V` determines two maps.
An operator on `V` acts on `W` by postcomposition. A coaction on
`U` acts by precomposition. Evaluation also detects identities when
the target includes one or two extra parameter objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.OperatorDuality
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]
    {U V X Y Z : C} [HasLeftDual U]

local notation "W" => ((ᘁU : C) ⊗ V)

/-- Evaluation for the adjunction `U ⊗ - ⊣ ᘁU ⊗ -`. -/
def eval (U V : C) [HasLeftDual U] : U ⊗ ((ᘁU : C) ⊗ V) ⟶ V :=
  (tensorLeftHomEquiv _ (ᘁU) U V).symm (𝟙 _)

/-- The adjunction evaluates a generalized point by ordinary composition. -/
theorem uncurry_eq (f : Z ⟶ W) :
    (tensorLeftHomEquiv Z (ᘁU) U V).symm f = U ◁ f ≫ eval U V := by
  simpa only [Category.comp_id, eval] using
    (tensorLeftHomEquiv_symm_naturality (Y := (ᘁU : C)) (Y' := U) (Z := V) f (𝟙 _))

theorem eval_ext {f g : Z ⟶ W} (h : U ◁ f ≫ eval U V = U ◁ g ≫ eval U V) : f = g :=
  (tensorLeftHomEquiv Z (ᘁU) U V).symm.injective (by rw [uncurry_eq, uncurry_eq, h])

/-- Evaluation on the right tensor extension of the internal Hom. -/
theorem eval_tensor (U V X : C) [HasLeftDual U] :
    U ◁ (α_ (ᘁU : C) V X).hom ≫ eval U (V ⊗ X) =
      (α_ U ((ᘁU : C) ⊗ V) X).inv ≫ eval U V ▷ X := by
  have h := tensorLeftHomEquiv_tensor (Y := (ᘁU : C)) (Y' := U)
    (Z := V) (𝟙 _) (𝟙 X)
  rw [id_tensorHom_id, Category.id_comp, tensorHom_id, uncurry_eq] at h
  exact h

theorem eval_ext_one {f g : Z ⟶ W ⊗ X}
    (h : U ◁ f ≫ (α_ U W X).inv ≫ eval U V ▷ X =
      U ◁ g ≫ (α_ U W X).inv ≫ eval U V ▷ X) : f = g := by
  apply (cancel_mono (α_ (ᘁU : C) V X).hom).mp
  apply eval_ext
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
    eval_tensor, h]

theorem eval_ext_two {f g : Z ⟶ (W ⊗ X) ⊗ Y}
    (h : U ◁ f ≫ (α_ U (W ⊗ X) Y).inv ≫ (α_ U W X).inv ▷ Y ≫ eval U V ▷ X ▷ Y =
      U ◁ g ≫ (α_ U (W ⊗ X) Y).inv ≫ (α_ U W X).inv ▷ Y ≫ eval U V ▷ X ▷ Y) : f = g := by
  apply (cancel_mono (α_ W X Y).hom).mp
  apply eval_ext_one
  convert congrArg (fun k => k ≫ (α_ V X Y).hom) h using 1 <;> monoidal

variable (U) in
/-- Postcomposition by the family `r`. -/
def post (r : V ⊗ X ⟶ V) : W ⊗ X ⟶ W :=
  tensorLeftHomEquiv _ (ᘁU) U V ((α_ U W X).inv ≫ eval U V ▷ X ≫ r)

variable (U) in
@[reassoc] theorem post_eval (r : V ⊗ X ⟶ V) :
    actRight U (post U r) ≫ eval U V = eval U V ▷ X ≫ r := by
  rw [actRight, Category.assoc, ← uncurry_eq, post, Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

variable [SymmetricCategory C]

variable (V) in
/-- Precomposition with `l` gives the coaction on the internal Hom. -/
def pre (l : U ⟶ U ⊗ X) : W ⟶ W ⊗ X :=
  tensorLeftHomEquiv W (ᘁU) U (V ⊗ X) (coactLeft l W ≫ eval U V ▷ X) ≫ (α_ (ᘁU : C) V X).inv

variable (V) in
@[reassoc] theorem pre_eval (l : U ⟶ U ⊗ X) :
    coactRight U (pre V l) ≫ eval U V ▷ X = coactLeft l W ≫ eval U V ▷ X := by
  rw [coactRight, Category.assoc, ← eval_tensor, ← whiskerLeft_comp_assoc,
    ← uncurry_eq, pre, Category.assoc, Iso.inv_hom_id, Category.comp_id, Equiv.symm_apply_apply]

variable (U) in
/-- Postcomposition preserves commutativity of a family. -/
theorem post_commute (r : V ⊗ X ⟶ V) (h : OperatorsCommute r r) :
    OperatorsCommute (post U r) (post U r) := by
  let a := post U r
  have e : actRight U a ▷ X ≫ actRight U a ≫ eval U V =
      eval U V ▷ X ▷ X ≫ r ▷ X ≫ r := by
    rw [post_eval, ← comp_whiskerRight_assoc, post_eval, comp_whiskerRight, Category.assoc]
  have eq : swap (U ⊗ W) X X ≫ actRight U a ▷ X ≫ actRight U a ≫ eval U V =
      actRight U a ▷ X ≫ actRight U a ≫ eval U V := by
    rw [e, ← swap_naturality_assoc, show swap V X X ≫ r ▷ X ≫ r = r ▷ X ≫ r from
      (operatorsCommute_self_iff r).mp h]
  apply (operatorsCommute_self_iff a).mpr
  apply eval_ext
  apply (cancel_epi ((α_ U W X).hom ▷ X ≫ (α_ U (W ⊗ X) X).hom)).mp
  unfold swap actRight at eq
  unfold rightSwap
  convert eq using 1 <;> monoidal

/-- Precomposition on the source and postcomposition on the target commute. -/
theorem post_pre (l : U ⟶ U ⊗ X) (r : V ⊗ Y ⟶ V) :
    post U r ≫ pre V l = pre V l ▷ Y ≫ swap W X Y ≫ post U r ▷ X := by
  let a := post U r
  let c := pre V l
  have eq : actRight U a ≫ coactRight U c ≫ eval U V ▷ X =
      coactRight U c ▷ Y ≫ swap (U ⊗ W) X Y ≫ actRight U a ▷ X ≫ eval U V ▷ X := by
    rw [pre_eval, actRight_coactLeft_assoc, ← comp_whiskerRight, post_eval, comp_whiskerRight,
      ← swap_naturality_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, pre_eval]
  apply eval_ext_one
  apply (cancel_epi (α_ U W Y).hom).mp
  unfold actRight coactRight swap at eq
  unfold swap
  convert eq using 1 <;> monoidal

variable (V) in
/-- Precomposition preserves symmetry of an iterated coaction. -/
theorem pre_symmetric (l : U ⟶ U ⊗ X) (hl : l ≫ l ▷ X ≫ rightSwap X U = l ≫ l ▷ X) :
    pre V l ≫ pre V l ▷ X ≫ rightSwap X W = pre V l ≫ pre V l ▷ X := by
  let c := pre V l
  let R := coactRight U c
  let L := coactLeft l W
  let E := eval U V ▷ X ▷ X
  have re : R ▷ X ≫ E = L ▷ X ≫ E := by
    dsimp only [R, L, E, c]
    rw [← comp_whiskerRight, pre_eval, comp_whiskerRight]
  have ex : R ≫ R ▷ X ≫ swap (U ⊗ W) X X ≫ E = L ≫ L ▷ X ≫ E := by
    rw [← swap_naturality (eval U V), ← Category.assoc (R ▷ X), re, Category.assoc,
      swap_naturality, coactRight_coactLeft_assoc, re]
  have h := congrArg (fun f => f ≫ swap V X X) ex
  simp only [Category.assoc, E, swap_naturality, swap_cancel_assoc] at h
  have sym := coactLeft_symmetric l hl W
  have eq : R ≫ R ▷ X ≫ swap (U ⊗ W) X X ≫ E = R ≫ R ▷ X ≫ E := by
    rw [ex, h, reassoc_of% sym]
  apply eval_ext_two
  dsimp only [R, c, E, coactRight, swap] at eq
  unfold rightSwap
  convert eq using 1 <;> monoidal

end CatLib.OperatorDuality
