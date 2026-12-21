/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:59:49 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.TranslatePair
public import CatLib.CategoryTheory.Abelian.RightExactRestriction

/-! # Translation is a balanced product for linear and right exact functors -/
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

instance exact_inclusion (P : Topologizing M) : PreservesFiniteColimits P.obj.ι := by
  have := P.obj.preservesCokernels_ι
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

universe u v
namespace Strong
variable (s : γ.Strong) (g : G) (i : submodules γ M)
    [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).PreservesMonomorphisms]
    [∀ X : C, (actionLeft M X).PreservesEpimorphisms]
local notation "D" => γ.grade 1
local notation "L" => γ.grade g
local notation "N" => i.val.obj
local notation "Q" => Topologizing.obj (Subtype.val (s.shift g i))

variable (k : Type*) [Field k] [Linear k C] [Linear k M]
    [∀ X : C, (actionLeft M X).Linear k] [∀ m : M, (actionRight C m).Linear k]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    [∀ m : M, PreservesFiniteColimits (actionRight C m)]

theorem pair_rex :
    rightExactBalanced (D).FullSubcategory (L).FullSubcategory (N).FullSubcategory
      (Q).FullSubcategory k (s.pair g i) := by
  constructor
  · intro n
    apply rightExactLinear_of_fullyFaithful k (Q).ι _ ((L).ι ⋙ actionRight C n.obj)
    refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
    intro X Y f
    change (f.hom ⊵ₗ n.obj) ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom ⊙ₗₘ 𝟙 n.obj)
    simp
  · intro X
    apply rightExactLinear_of_fullyFaithful k (Q).ι _ ((N).ι ⋙ actionLeft M X.obj)
    refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
    intro n q f
    change (X.obj ⊴ₗ f.hom) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 X.obj ⊙ₗₘ f.hom)
    simp

omit [Linear k C] [∀ m : M, (actionRight C m).Linear k] [∀ m : M, PreservesFiniteColimits (actionRight C m)] in
theorem section_rex :
    rightExactLinear k (Q).FullSubcategory (N).FullSubcategory
      (s.pairSection g i).sectionFunctor :=
  rightExactLinear_of_fullyFaithful k (N).ι _ ((Q).ι ⋙ actionLeft M (s.back g)) (Iso.refl _)

def relativeProduct : RelativeDeligneTensorProduct.{v,u}
    (C := (D).FullSubcategory) (M := (L).FullSubcategory)
    («N» := (N).FullSubcategory) (P := (Q).FullSubcategory) k :=
  (s.pairSection g i).product k (s.section_rex g i k) (s.pair_rex g i k)

theorem pair_bilinear : bilinearBalanced k (s.pair g i) :=
  ⟨fun n => ⟨rightExactFunctor_le_additiveFunctor _ _ _ ((s.pair_rex g i k).1 n).1,
      ((s.pair_rex g i k).1 n).2⟩,
    fun X => ⟨rightExactFunctor_le_additiveFunctor _ _ _ ((s.pair_rex g i k).2 X).1,
      ((s.pair_rex g i k).2 X).2⟩⟩

theorem translate_product (Z : Type*) [Category* Z] [Preadditive Z] [Linear k Z] :
    (balancedRestriction Z (s.pair g i) (s.pair_bilinear g i k)).IsEquivalence := by
  have h := s.section_rex g i k
  have : (s.pairSection g i).sectionFunctor.Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ h.1
  have := h.2
  exact (s.pairSection g i).linear_universal k _

end Strong
end CatLib.TensorGrading
