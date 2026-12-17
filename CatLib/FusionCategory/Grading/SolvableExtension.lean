/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:58:40 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CyclicImages
public import CatLib.FusionCategory.Grading.NilpotentExtension
public import CatLib.FusionCategory.Grading.SolvableTower

/-! # Morita invariance and solvable group extensions of solvable categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical CatLib.SerreSubcategory
attribute [local instance] FusionCenter.centerRigid
attribute [local instance] Abelian.hasFiniteBiproducts FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
    {P : Type*} [Category* P] [FusionCategory k P]

/-- A tensor equivalence preserves cyclic nilpotence. -/
theorem CyclicallyNilpotentSubcategory.of_equivalence
    (t : CyclicallyNilpotentSubcategory (⊤ : ObjectProperty P)) (e : P ≌ C)
    [e.functor.Monoidal] [e.functor.Linear k] :
    CyclicallyNilpotentSubcategory (⊤ : ObjectProperty C) := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have h := (TensorConstituents.ofFunctor k e.functor).cyclicTower t
  rwa [TensorConstituents.image_top_equivalence] at h

/-- A solvable extension of a cyclically nilpotent category remains
cyclically nilpotent. -/
theorem FusionGrading.cyclicallyNilpotent_of_neutral [Fintype (SimpleClass C)]
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (γ : FusionGrading k C G) (faithful : γ.IsFaithful)
    (e : P ≌ γ.Component 1) [e.functor.Monoidal] [e.functor.Linear k]
    (t : CyclicallyNilpotentSubcategory (⊤ : ObjectProperty P)) :
    CyclicallyNilpotentSubcategory (⊤ : ObjectProperty C) := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have h := (TensorConstituents.ofFunctor k (γ.neutralInclusion e)).cyclicTower t
  rw [γ.image_neutralInclusion e] at h
  exact γ.cyclicallyNilpotent_of_solvable faithful h

variable [CharZero k]

/-- A cyclically nilpotent Morita partner suffices in any universes. -/
theorem solvable_of_cyclicPartner (t : CyclicallyNilpotentSubcategory (⊤ : ObjectProperty P))
    (h : HaveEquivalentCenters k C P) : IsSolvableFusion k C := by
  obtain ⟨M,e,_,⟨_⟩,centers⟩ := h.exists_sizedPartner
  exact ⟨M,t.of_equivalence (k := k) e,centers⟩

/-- EGNO 9.8.5(i), closure under solvable extensions. -/
theorem FusionGrading.solvable [Fintype (SimpleClass C)]
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (γ : FusionGrading k C G) (faithful : γ.IsFaithful)
    (neutral : IsSolvableFusion k (γ.Component 1)) : IsSolvableFusion k C := by
  obtain ⟨P,t,z⟩ := neutral
  obtain ⟨B,h,δ,f,e,⟨_⟩,_⟩ := γ.exists_morita_extension faithful
    (categoricallyMoritaEquivalent_iff_equivalentCenters.mpr z)
  let := SimpleClass.fintype k B.carrier
  exact solvable_of_cyclicPartner (δ.cyclicallyNilpotent_of_neutral f e t) h.equivalentCenters

end CatLib
