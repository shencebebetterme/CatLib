/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:10:06 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Restriction
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites


/-! # Dualizing the test for right exact functors

Test on the opposite of the module category to obtain a statement
about left exact linear presheaves, with all natural transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
variable (k : Type u) [CommRing k]
  {C : Type u₁} {D : Type u₂} {A : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} A]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [Preadditive A] [Linear k A]

variable (C A)

def leftExact : ObjectProperty (Cᵒᵖ ⥤ A) := fun H => PreservesFiniteLimits H ∧ H.Linear k

abbrev Presheaf := (leftExact k C A).FullSubcategory

variable {k C A}

def dual (H : Presheaf k C A) : Rex k C Aᵒᵖ :=
  ⟨H.obj.rightOp,by
    have : PreservesFiniteLimits H.obj := H.property.1
    have : H.obj.Linear k := H.property.2
    exact ⟨preservesFiniteColimits_rightOp _,⟨fun f r =>
      congrArg Quiver.Hom.op (H.obj.map_smul r f.op)⟩⟩⟩

def undual (H : Rex k C Aᵒᵖ) : Presheaf k C A :=
  ⟨H.obj.leftOp,by
    have : PreservesFiniteColimits H.obj := H.property.1
    have : H.obj.Linear k := H.property.2
    exact ⟨preservesFiniteLimits_leftOp _,⟨fun f r =>
      congrArg Quiver.Hom.unop (H.obj.map_smul r f.unop)⟩⟩⟩

variable (k C A)

/-- Change the variance and interchange finite limits with finite colimits. -/
def duality : Presheaf k C A ≌ (Rex k C Aᵒᵖ)ᵒᵖ where
  functor :=
    { obj H := op (dual H)
      map f := (ObjectProperty.homMk f.hom.rightOp).op }
  inverse :=
    { obj H := undual H.unop
      map f := ObjectProperty.homMk f.unop.hom.leftOp }
  unitIso := NatIso.ofComponents (fun H => ObjectProperty.isoMk _ H.obj.rightOpLeftOpIso.symm)
    (by intro X Y f; apply ObjectProperty.hom_ext; ext; simp)
  counitIso := NatIso.ofComponents (fun H => (ObjectProperty.isoMk _ H.unop.obj.leftOpRightOpIso.symm).op)
    (by intro X Y f; apply Quiver.Hom.unop_inj; apply ObjectProperty.hom_ext; ext; simp)
  functor_unitIso_comp X := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    ext
    simp [dual]

variable {k C} (F : Rex k C D)

theorem op_linear : F.obj.op.Linear k :=
  have : F.obj.Linear k := F.property.2
  ⟨fun f r => congrArg Quiver.Hom.op (F.obj.map_smul r f.unop)⟩

/-- Restriction on left exact presheaves. -/
def pull : Presheaf k D A ⥤ Presheaf k C A :=
  (leftExact k C A).lift
    ((leftExact k D A).ι ⋙ (Functor.whiskeringLeft _ _ A).obj F.obj.op) (fun H => by
      have : PreservesFiniteColimits F.obj := F.property.1
      have := preservesFiniteLimits_op F.obj
      have := op_linear F
      have : PreservesFiniteLimits H.obj := H.property.1
      have : H.obj.Linear k := H.property.2
      exact ⟨inferInstanceAs (PreservesFiniteLimits (F.obj.op ⋙ H.obj)),
        inferInstanceAs ((F.obj.op ⋙ H.obj).Linear k)⟩)

theorem pull_isEquivalence [(restrict F Aᵒᵖ).IsEquivalence] :
    (pull A F).IsEquivalence := by
  have h : (pull A F ⋙ (duality k C A).functor).IsEquivalence :=
    inferInstanceAs ((duality k D A).functor ⋙ (restrict F Aᵒᵖ).op).IsEquivalence
  exact Functor.isEquivalence_of_comp_right _ (duality k C A).functor

end CatLib.Kelly
