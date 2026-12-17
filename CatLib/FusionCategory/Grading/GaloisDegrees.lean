/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:11:59 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.ModuleGaloisIso
public import CatLib.TensorCategory.Deequivariantization.TwistTensor
public import CatLib.TensorCategory.Module.BimodulePresentation

/-! # Homogeneous bimodules for a central Galois algebra

An A-bimodule has degree g if the left action is the right action
transported across the central half-braiding and twisted by g⁻¹.
The neutral rule recovers the standard left action on a right module.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory Limits MonoidalCategory CentralMonObj Bimodule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C G : Type*} [Category* C] [MonoidalCategory C] [Group G]
    (A : Mon C) [CentralMonObj A.X] (ρ : G →* End A)

local notation "c" => HalfBraiding.β (crossing A.X)

/-- The relation between the two actions on a degree-g bimodule. -/
def IsDegree (g : G) (P : Bimod A A) : Prop :=
  P.actLeft = (c P.X).hom ≫ P.X ◁ actHom A ρ g⁻¹ ≫ P.actRight

@[simp] theorem isDegree_one (P : Bimod A A) :
    IsDegree A ρ 1 P ↔ inducedLeft A P := by
  simp [IsDegree,inducedLeft]

variable {A ρ}
/-- The relation is inherited along maps monic on the underlying objects. -/
theorem IsDegree.of_mono {g : G} {P Q : Bimod A A} (h : IsDegree A ρ g Q)
    (f : P ⟶ Q) [Mono f.hom] : IsDegree A ρ g P := by
  unfold IsDegree at *
  apply (cancel_mono f.hom).mp
  rw [f.left_act_hom,h, HalfBraiding.naturality_assoc, Category.assoc, Category.assoc,
    f.right_act_hom, whisker_exchange_assoc]

variable (A ρ)

/-- Keep the given right action and twist only the induced left action. -/
def homogeneousBimod (central : IsCentralAction A ρ) (g : G) (M : RightModules A.X) :
    Bimod A A where
  X := M.A
  actRight := M.a
  actRight_one := M.action.unit
  right_assoc := M.action.assoc
  actLeft := leftAction ((twist A ρ g).obj M).action
  one_actLeft := leftAction_unit _
  left_assoc := leftAction_assoc _
  middle_assoc := by
    have l : leftAction ((twist A ρ g).obj M).action =
        actHom A ρ g⁻¹ ▷ M.A ≫ leftAction M.action := by
      change (c M.A).hom ≫ M.A ◁ actHom A ρ g⁻¹ ≫ M.a =
        actHom A ρ g⁻¹ ▷ M.A ≫ (c M.A).hom ≫ M.a
      rw [← Category.assoc, ← central.central, Category.assoc]
    rw [l,comp_whiskerRight,Category.assoc]
    change _ ▷ _ ≫ leftAction M.action ▷ A.X ≫ M.action.act = _
    rw [leftAction_middle, associator_naturality_left_assoc, whisker_exchange_assoc]
    rfl

/-- The constructed bimodule has precisely the requested action rule. -/
theorem degree_homogeneousBimod (central : IsCentralAction A ρ) (g : G)
    (M : RightModules A.X) : IsDegree A ρ g (homogeneousBimod A ρ central g M) := rfl

/-- Free left bimodule with its existing right action. -/
abbrev outer (M : RightModules A.X) : Bimod A A :=
  (fromActionModules A A).obj ((leftActionMonad (RightModules A.X) A.X).free.obj M)

/-- The canonical bimodule map from the free object is the given left action. -/
def outerAction (P : Bimod A A) : outer A (right P) ⟶ P :=
  let M := (toActionModules A A).obj P
  let f : (leftActionMonad (RightModules A.X) A.X).free.obj (right P) ⟶ M :=
    ⟨M.a, M.assoc.symm⟩
  (fromActionModules A A).map f

end CatLib.GaloisAlgebra
