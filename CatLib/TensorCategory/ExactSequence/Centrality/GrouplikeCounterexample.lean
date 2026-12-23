/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:55:06 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.ActingGroup
public import CatLib.TensorCategory.Equivariantization.FPDim
public import CatLib.TensorCategory.Equivariantization.Fusion
public import CatLib.TensorCategory.Crossed.Trivial
public import CatLib.Models.FiniteVectorSpaces
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-! # A two-element action distinguishing the induced Hopf algebra from its dual

The action is trivial on finite vector spaces over the field of two elements.
The automorphism group of the induced central algebra has two elements,
while the coend has only one grouplike.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory Limits MonoidalCategory RelativeCenter EquivariantObject
set_option backward.isDefEq.respectTransparency false

theorem forget_equivariantization (k : Type*) [Field k] (G : Type) [Group G]
    (D : Type 1) [Category.{0} D] [TensorCategory k D] [CategoricalGroupAction G D]
    [TensorGroupAction k G D] :
    letI := EquivariantObject.isTensorCategory k G D
    letI := TensorCategory.ofExisting k (EquivariantObject G D)
    Equivariantization k (EquivariantObject.forget G D) G := by
  let := EquivariantObject.isTensorCategory k G D
  let := TensorCategory.ofExisting k (EquivariantObject G D)
  let F := EquivariantObject.forget G D
  exact ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,𝟭 _,𝟭 _,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    F.leftUnitor ≪≫ F.rightUnitor.symm,
    inferInstanceAs (F.leftUnitor.hom ≫ F.rightUnitor.inv).IsMonoidal⟩

namespace TwoElementAction
local notation "K" => ZMod 2
local notation "G" => Multiplicative (ZMod 2)

theorem only_one {H : Type} [Ring H] [HopfAlgebra (ZMod 2) H]
    (e : H ≃ₐ[K] (G → K)) : Subsingleton (GroupLike (K) H) := by
  have one (x : GroupLike (K) H) (g : G) : e x.val g = 1 := by
    have t := x.2.isUnit.map ((Pi.evalAlgHom (K) (fun _ : G => K) g).comp e.toAlgHom)
    have ne : e x.val g ≠ 0 := t.ne_zero
    exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ ne
  constructor
  intro x y
  apply GroupLike.ext
  exact e.injective (funext fun g => (one x g).trans (one y g).symm)

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [TensorCategory (ZMod 2) C] [TensorCategory (ZMod 2) D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor (ZMod 2) F] {R L : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)

theorem gap (h : Equivariantization (K) F (G)) :
    ∃ (d : DominantBySubobjects F) (n : IsNormalTensorFunctor F),
      Nat.card (Aut (inducedUnitAlgebra (liftRight b).2)) = 2 ∧
      Subsingleton (GroupLike (K) (kernelHopf (K) a n d).val) := by
  have d := h.dominant (K)
  have n := h.normal (K) a
  obtain ⟨e⟩ := h.functions (K) a n d
  refine ⟨d,n,?_,only_one e⟩
  rw [h.aut_card (K) a b,Nat.card_eq_fintype_card]
  decide

open scoped FiniteVectorSpaces
attribute [local instance] Abelian.hasFiniteBiproducts
section
variable (E : Type 1) [Category.{0} E] [TensorCategory (ZMod 2) E]
  [CategoricalGroupAction (Multiplicative (ZMod 2)) E]
  [TensorGroupAction (ZMod 2) (Multiplicative (ZMod 2)) E]
local notation "U" => EquivariantObject.forget (G) E

def Discrepancy : Prop :=
  letI := EquivariantObject.isTensorCategory (K) (G) E
  letI := TensorCategory.ofExisting (K) (EquivariantObject (G) E)
  letI : IsTensorFunctor (K) (U) := { exactSeq := fun _ h => h.map_of_exact _ }
  ∃ (d : DominantBySubobjects (U)) (n : IsNormalTensorFunctor (U)),
    Nat.card (Aut (inducedUnitAlgebra (liftRight (coinductionAdjunction (G) E)).2)) = 2 ∧
    Subsingleton (GroupLike (K) (kernelHopf (K) (inductionAdjunction (G) E) n d).val)

theorem discrepancy : Discrepancy E := by
  let := EquivariantObject.isTensorCategory (K) (G) E
  let := TensorCategory.ofExisting (K) (EquivariantObject (G) E)
  let : IsTensorFunctor (K) (U) := { exactSeq := fun _ h => h.map_of_exact _ }
  exact gap (inductionAdjunction (G) E) (coinductionAdjunction (G) E)
    (forget_equivariantization (K) (G) E)

end

/-- Counterexample to the grouplike claims in Lemma 5.12 and Proposition 5.15
of arXiv:1006.0569v1. The kernel here is the actual kernel of the forgetful functor. -/
theorem counterexample :
    letI := TensorCategory.ofExisting (K) (FGModuleCat.{0} (K))
    letI := CategoricalGroupAction.trivial (G) (FGModuleCat.{0} (K))
    letI := TensorGroupAction.trivial (K) (G) (FGModuleCat.{0} (K))
    Discrepancy (FGModuleCat.{0} (K)) := by
  let := TensorCategory.ofExisting (K) (FGModuleCat.{0} (K))
  let := CategoricalGroupAction.trivial (G) (FGModuleCat.{0} (K))
  let := TensorGroupAction.trivial (K) (G) (FGModuleCat.{0} (K))
  exact discrepancy _

end TwoElementAction
end CatLib.TensorFunctor
