/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Linear

@[expose] public section
/-! # Bimodules over an algebra of a linear monoidal category -/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

theorem hom_injective (M N : Bimod A B) :
    Function.Injective (fun f : M ⟶ N => f.hom) := fun _ _ h => Bimod.hom_ext _ _ h

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

theorem whiskerLeft_neg' (X : C) {Y Z : C} (f : Y ⟶ Z) : X ◁ (-f) = -(X ◁ f) :=
  (tensorLeft X).map_neg

theorem neg_whiskerRight' {Y Z : C} (f : Y ⟶ Z) (X : C) : (-f) ▷ X = -(f ▷ X) :=
  (tensorRight X).map_neg

theorem whiskerLeft_sub' (X : C) {Y Z : C} (f g : Y ⟶ Z) : X ◁ (f - g) = X ◁ f - X ◁ g :=
  (tensorLeft X).map_sub

theorem sub_whiskerRight' {Y Z : C} (f g : Y ⟶ Z) (X : C) : (f - g) ▷ X = f ▷ X - g ▷ X :=
  (tensorRight X).map_sub

theorem whiskerLeft_nsmul' (X : C) {Y Z : C} (n : ℕ) (f : Y ⟶ Z) : X ◁ (n • f) = n • X ◁ f :=
  (tensorLeft X).map_nsmul

theorem nsmul_whiskerRight' {Y Z : C} (n : ℕ) (f : Y ⟶ Z) (X : C) : (n • f) ▷ X = n • f ▷ X :=
  (tensorRight X).map_nsmul

theorem whiskerLeft_zsmul' (X : C) {Y Z : C} (n : ℤ) (f : Y ⟶ Z) : X ◁ (n • f) = n • X ◁ f :=
  (tensorLeft X).map_zsmul

theorem zsmul_whiskerRight' {Y Z : C} (n : ℤ) (f : Y ⟶ Z) (X : C) : (n • f) ▷ X = n • f ▷ X :=
  (tensorRight X).map_zsmul

local instance homZero (M N : Bimod A B) : Zero (M ⟶ N) :=
  ⟨{ hom := 0, left_act_hom := by simp, right_act_hom := by simp }⟩

local instance homAdd (M N : Bimod A B) : Add (M ⟶ N) :=
  ⟨fun f g =>
    { hom := f.hom + g.hom
      left_act_hom := by
        simp [Preadditive.comp_add, Preadditive.add_comp, MonoidalPreadditive.whiskerLeft_add]
      right_act_hom := by
        simp [Preadditive.comp_add, Preadditive.add_comp, MonoidalPreadditive.add_whiskerRight] }⟩

local instance homNeg (M N : Bimod A B) : Neg (M ⟶ N) :=
  ⟨fun f =>
    { hom := -f.hom
      left_act_hom := by simp [whiskerLeft_neg']
      right_act_hom := by simp [neg_whiskerRight'] }⟩

local instance homSub (M N : Bimod A B) : Sub (M ⟶ N) :=
  ⟨fun f g =>
    { hom := f.hom - g.hom
      left_act_hom := by
        simp [Preadditive.comp_sub, Preadditive.sub_comp, whiskerLeft_sub']
      right_act_hom := by
        simp [Preadditive.comp_sub, Preadditive.sub_comp, sub_whiskerRight'] }⟩

local instance homNSMul (M N : Bimod A B) : SMul ℕ (M ⟶ N) :=
  ⟨fun n f =>
    { hom := n • f.hom
      left_act_hom := by
        simp [whiskerLeft_nsmul']
      right_act_hom := by
        simp [nsmul_whiskerRight'] }⟩

local instance homZSMul (M N : Bimod A B) : SMul ℤ (M ⟶ N) :=
  ⟨fun n f =>
    { hom := n • f.hom
      left_act_hom := by
        simp [whiskerLeft_zsmul']
      right_act_hom := by
        simp [zsmul_whiskerRight'] }⟩

@[simp] theorem zero_hom (M N : Bimod A B) : (0 : M ⟶ N).hom = 0 := rfl

local instance bimodAddCommGroup (M N : Bimod A B) : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup (fun f : M ⟶ N => f.hom) (hom_injective M N) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Bimodules over two algebras of a preadditive monoidal category whose tensor product is
additive in each variable form a preadditive category. -/
local instance bimodPreadditive : Preadditive (Bimod A B) where
  homGroup M N := bimodAddCommGroup M N
  add_comp _ _ _ _ _ _ := Bimod.hom_ext _ _ (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Bimod.hom_ext _ _ (Preadditive.comp_add ..)

instance forget_additive : (forget (A := A) (B := B)).Additive where
  map_add := rfl

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

local instance homSMul (M N : Bimod A B) : SMul k (M ⟶ N) :=
  ⟨fun r f =>
    { hom := r • f.hom
      left_act_hom := by
        simp [Linear.comp_smul, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul]
      right_act_hom := by
        simp [Linear.comp_smul, Linear.smul_comp, MonoidalLinear.smul_whiskerRight] }⟩

/-- Bimodules over two algebras of a `k`-linear monoidal category whose tensor product is
`k`-linear in each variable form a `k`-linear category. -/
local instance bimodLinear : Linear k (Bimod A B) where
  homModule M N :=
    Function.Injective.module k
      ({ toFun := fun f : M ⟶ N => f.hom, map_zero' := rfl, map_add' := fun _ _ => rfl } :
        (M ⟶ N) →+ (M.X ⟶ N.X)) (hom_injective M N) fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := Bimod.hom_ext _ _ (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Bimod.hom_ext _ _ (Linear.comp_smul ..)

end Preadditive

end Bimod

section BimodCatB

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace BimodCatB

variable (A : Mon C)

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

end BimodCatB

end BimodCatB
