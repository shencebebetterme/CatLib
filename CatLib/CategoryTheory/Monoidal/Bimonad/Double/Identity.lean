/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:34:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Right

/-! # The Hopf algebra of the ordinary coend -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory Category MonoidalCategory Bimonad
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

instance identity : IsBimonad (Monad.id C) where
  toOplaxMonoidal := inferInstanceAs (𝟭 C).OplaxMonoidal
  unit_tensor X Y := by change 𝟙 _ ≫ 𝟙 _ = 𝟙 X ⊗ₘ 𝟙 Y; simp
  unit_one := id_comp _
  mul_tensor X Y := by
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 X ⊗ₘ 𝟙 Y)
    simp
  mul_one := rfl

theorem identity_fusion :
    LeftFusionInvertible (Monad.id C) ∧ RightFusionInvertible (Monad.id C) := by
  constructor <;> intro X Y
  · change IsIso (𝟙 (X ⊗ Y) ≫ X ◁ 𝟙 Y)
    simp
    infer_instance
  · change IsIso (𝟙 (X ⊗ Y) ≫ (𝟙 X) ▷ Y)
    simp
    infer_instance

namespace Braided
variable [BraidedCategory C] [RigidCategory C] (P : Centralizer (𝟭 C))
open scoped HopfObj

@[instance_reducible]
def ordinaryHopf : HopfObj (P (𝟙_ C)).obj :=
  (coend_hopf (T := Monad.id C) P identity_fusion.1 identity_fusion.2).choose

theorem ordinary_invertible : IsIso (ordinaryHopf P).antipode :=
  (coend_hopf (T := Monad.id C) P identity_fusion.1 identity_fusion.2).choose_spec.1

theorem ordinary_structure : (ordinaryHopf P).toBimonObj =
    coendBialgebra (T := Monad.id C) P :=
  (coend_hopf (T := Monad.id C) P identity_fusion.1 identity_fusion.2).choose_spec.2

variable (q : Universal (𝟭 C) (𝟭 C))

/-- Choose the given coend itself at the unit, avoiding an extra unit factor. -/
def based : Centralizer (𝟭 C) := by
  classical
  intro X
  by_cases e : X = 𝟙_ C
  · subst X
    exact q.pre (leftUnitorNatIso C)
  · exact right q X

theorem based_unit : based q (𝟙_ C) = q.pre (leftUnitorNatIso C) := by
  classical
  simp [based]

theorem ordinary_exists (p : Universal (tensorLeft (𝟙_ C)) (𝟭 C))
    (h : based q (𝟙_ C) = p) :
    ∃ a : HopfObj p.obj, IsIso a.antipode := by
  subst p
  exact ⟨ordinaryHopf (based q), ordinary_invertible (based q)⟩

@[instance_reducible]
def onCoend : HopfObj q.obj :=
  (ordinary_exists q _ (based_unit q)).choose

theorem onCoend_invertible : IsIso (onCoend q).antipode :=
  (ordinary_exists q _ (based_unit q)).choose_spec

end Braided
end CatLib.HopfDouble
