/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:58:49 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.PairSection

/-! # Translation on arbitrary neutral submodules as a split action pairing -/
@[expose] public section
noncomputable section
namespace CatLib.TensorGrading
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {G C M : Type*} [Group G] [Category* C] [Abelian C] [MonoidalCategory C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M]
  {γ : TensorGrading G C} {g h : G} {X Y : C} {m n : M}


attribute [local instance] SubcategoryAction.left SubcategoryAction.submodule
open SubcategoryAction
set_option maxHeartbeats 1100000

instance neutral (γ : TensorGrading G C) : (γ.grade 1).IsMonoidal where
  prop_unit := γ.one
  prop_tensor X Y p q := by simpa [grade] using γ.tensor p q

instance right_neutral (γ : TensorGrading G C) (g : G) :
    RestrictedTensor.RightStable (γ.grade 1) (γ.grade g) where
  tensor p q := by simpa [grade] using γ.tensor p q

instance left_neutral (γ : TensorGrading G C) (g : G) :
    RestrictedTensor.LeftStable (γ.grade 1) (γ.grade g) where
  tensor p q := by simpa [grade] using γ.tensor p q

def submodules (γ : TensorGrading G C) (M : Type*) [Category* M] [Abelian M]
    [MonoidalLeftAction C M] := {P : Topologizing M // γ.Stable P}

instance submodule_stable (i : submodules γ M) :
    SubcategoryAction.Stable (γ.grade 1) i.val.obj :=
  ⟨fun X _ => i.property X.property⟩

namespace Strong
variable (s : γ.Strong) (g : G) (i : submodules γ M)
    [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).PreservesMonomorphisms]
    [∀ X : C, (actionLeft M X).PreservesEpimorphisms]

def shift : submodules γ M := ⟨s.translate g i.val,s.stable i.property g⟩

local notation "D" => γ.grade 1
local notation "L" => γ.grade g
local notation "N" => i.val.obj
local notation "Q" => Topologizing.obj (Subtype.val (s.shift g i))

theorem act : ∀ {X m}, (L) X → (N) m → (Q) (X ⊙ₗ m) := fun p q => s.moves i.property p q

def pair : BalancedBifunctor (D).FullSubcategory (L).FullSubcategory
    (N).FullSubcategory (Q).FullSubcategory :=
  pairing D L N Q (s.act g i)

def slices : (s.pair g i).LeftSlices (D).FullSubcategory :=
  SubcategoryAction.slices D L N Q (s.act g i)

def pairSection : BalancedBifunctor.Splitting (s.pair g i) ⊤ ⊤ :=
  SubcategoryAction.pairSection («D» := D) («L» := L) («N» := N) («Q» := Q) (s.cancel g)
    (fun p => by simpa [grade] using γ.tensor (s.second g) p) (fun p => p) (s.act g i) (s.first g)

end Strong
end CatLib.TensorGrading
