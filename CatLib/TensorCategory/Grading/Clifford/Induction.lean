/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:42:46 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Sectors
public import CatLib.CategoryTheory.Abelian.Topologizing.Free
public import CatLib.TensorCategory.Module.FreeBalanced.Universal

/-! # Free generators of the action pairing on a transitive graded module -/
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

variable {P Q : Topologizing M}

variable {I : Type*} [MulAction G I] {x y z : I}


attribute [local instance] SubcategoryAction.left SubcategoryAction.right SubcategoryAction.submodule
open BalancedBifunctor.Free
variable [MonoidalPreadditive C] [∀ m : M, (actionRight C m).Additive]
    (s : γ.Crossed) (W : GradedModule γ I M) (x : I)

instance GradedModule.stable :
    SubcategoryAction.Stable (γ.sector x x).obj (W.part x).obj :=
  ⟨fun X _ => sector_act W X.property⟩

def GradedModule.pair :
    BalancedBifunctor (γ.sector x x).obj.FullSubcategory C (W.part x).obj.FullSubcategory M :=
  SubcategoryAction.balanced _ _ (SubcategoryAction.Stable.closed (D := (γ.sector x x).obj))

namespace Crossed
variable [MulAction.IsPretransitive G I]

def rep (G : Type*) [Group G] {I : Type*} [MulAction G I] [MulAction.IsPretransitive G I]
    (x y : I) : G := (MulAction.exists_smul_eq G x y).choose

theorem rep_smul (y : I) : rep G x y • x = y :=
  (MulAction.exists_smul_eq G x y).choose_spec

def basis (y : I) : C := s.line (rep G x y)

theorem free_tensor :
    SumGenerators.Free (BalancedBifunctor.Free.orbit (γ.sector x x).obj.FullSubcategory (s.basis x)) := by
  apply (γ.sectors x).free
  · intro y A B
    have := (s.invertible (rep G x y)).isEquivalence_tensorLeft
    exact (((Functor.FullyFaithful.ofFullyFaithful (tensorLeft (s.line (rep G x y)))).map_bijective _ _)).comp
      ((Functor.FullyFaithful.ofFullyFaithful (γ.sector x x).obj.ι).map_bijective _ _)
  · intro y A
    exact sector_tensor (in_sector (s.grade _) (rep_smul x y)) A.property
  · intro y X p
    obtain ⟨V,⟨e⟩,_⟩ := s.invertible (rep G x y)
    have v := inverse_grade (s.grade _) (s.invertible _) e
    have a := in_sector v (inv_smul_eq_iff.mpr (rep_smul x y).symm)
    exact ⟨⟨V ⊗ X,sector_tensor a p⟩,⟨(α_ _ _ _).symm ≪≫ (e ▷ᵢ X) ≪≫ λ_ X⟩⟩

theorem free_action :
    SumGenerators.Free (fun y => (W.pair x).second (s.basis x y)) := by
  apply W.decomposition.free
  · intro y A B
    have h : (fun f : A ⟶ B => ((W.pair x).second (s.basis x y)).map f) =
        (fun f : A ⟶ B => (actionLeft M (s.line (rep G x y))).map f.hom) := by
      ext1 f
      exact id_actionHom _ f.hom
    rw [h]
    exact (((Functor.FullyFaithful.ofFullyFaithful (actionLeft M (s.line (rep G x y)))).map_bijective _ _)).comp
      ((Functor.FullyFaithful.ofFullyFaithful (W.part x).obj.ι).map_bijective _ _)
  · intro y A
    exact sector_act W (in_sector (s.grade _) (rep_smul x y)) A.property
  · intro y m p
    obtain ⟨V,⟨e⟩,_⟩ := s.invertible (rep G x y)
    have v := inverse_grade (s.grade _) (s.invertible _) e
    have a := in_sector v (inv_smul_eq_iff.mpr (rep_smul x y).symm)
    exact ⟨⟨V ⊙ₗ m,sector_act W a p⟩,
      ⟨(αₗ _ _ _).symm ≪≫ (actionRight C m).mapIso e ≪≫ λₗ[C] m⟩⟩

end Crossed
end CatLib.TensorGrading
