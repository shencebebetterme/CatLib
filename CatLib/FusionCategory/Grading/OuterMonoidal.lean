/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:00:38 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossingCore
public import CatLib.FusionCategory.Grading.OuterTransport

/-! # The monoidal autoequivalences determined by passage through a line -/

@[expose] public section
noncomputable section
namespace CatLib.LinearGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {G : Type u} [Group G] (γ : LinearGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component 1)

open Category FactorTrees
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open FactorTransport
variable (g : G)

def psiUnit : (P.twist g).obj (𝟙_ D) ≅ 𝟙_ D :=
  P.cancelLine g (P.move g (𝟙_ D) ≪≫ (Intertwines.unit (P.X g)).symm)

theorem psiUnit_square : Intertwines (P.move g (𝟙_ D)) (Intertwines.unit (P.X g))
    (P.psiUnit g).hom.hom (𝟙 _) := by
  unfold Intertwines psiUnit
  rw [cancelLine_hom,Iso.trans_hom,Iso.symm_hom,assoc,Iso.inv_hom_id,whiskerLeft_id]

theorem psi_square (V W : D) :
    Intertwines (P.move g (V ⊗ W)) (stack (P.move g V) (P.move g W))
      (P.psi g V W).hom.hom (𝟙 _) := by
  unfold Intertwines
  rw [whiskerLeft_id,comp_id]
  exact (P.psi_spec g V W).symm

theorem move_square {V W : D} (f : V ⟶ W) :
    Intertwines (P.move g V) (P.move g W) ((P.twist g).map f).hom f.hom :=
  P.move_natural g f

/-- This monoidal structure has tensorator ψ⁻¹ by construction. -/
def outerCore : (P.twist g).CoreMonoidal := by
  let := (P.inv g).isEquivalence_tensorRight
  let c := Intertwines.crossingCore (P.twist g ⋙ I) I (P.X g)
    (P.move g) (fun {_ _} f => P.move_square g f)
    ((I).mapIso (P.psiUnit g)) (fun X Y => (I).mapIso (P.psi g X Y))
    (P.psiUnit_square g) (P.psi_square g)
  exact ⟨(P.psiUnit g).symm, fun V W => (P.psi g V W).symm,
    fun f Z => (γ.component 1).hom_ext (c.μIso_hom_natural_left f Z),
    fun Z f => (γ.component 1).hom_ext (c.μIso_hom_natural_right Z f),
    fun X Y Z => (γ.component 1).hom_ext (c.associativity X Y Z),
    fun X => (γ.component 1).hom_ext (c.left_unitality X),
    fun X => (γ.component 1).hom_ext (c.right_unitality X)⟩

end Frame

end CatLib.LinearGrading
