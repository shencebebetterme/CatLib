/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:00:38 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.IntertwiningSquare
public import CatLib.FusionCategory.Grading.OuterTransport

/-! # The monoidal autoequivalences determined by passage through a line -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G] (γ : FusionGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component k C 1)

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
  refine Functor.CoreMonoidal.mk' (P.psiUnit g).symm (fun V W => (P.psi g V W).symm) ?_ ?_ ?_ ?_ ?_
  · intro V W f T
    apply (γ.component k C 1).hom_ext
    exact Intertwines.determined
      ((P.psi_square g V T).comp ((P.move_square g f).whiskerR (P.move g T)))
      ((P.move_square g (f ▷ T)).comp (P.psi_square g W T)) (by rw [id_comp,comp_id]; rfl)
  · intro V W T f
    apply (γ.component k C 1).hom_ext
    exact Intertwines.determined
      ((P.psi_square g T V).comp ((P.move_square g f).whiskerL (P.move g T)))
      ((P.move_square g (T ◁ f)).comp (P.psi_square g T W)) (by rw [id_comp,comp_id]; rfl)
  · intro A B V
    apply (γ.component k C 1).hom_ext
    exact Intertwines.determined
      ((P.psi_square g (A ⊗ B) V).comp (((P.psi_square g A B).whiskerR (P.move g V)).comp
        (Intertwines.associator _ _ _)))
      ((P.move_square g (α_ A B V).hom).comp ((P.psi_square g A (B ⊗ V)).comp
        ((P.psi_square g B V).whiskerL (P.move g A)))) (by simp only [id_comp,comp_id,whiskerLeft_id,id_whiskerRight]; rfl)
  · intro A
    apply (γ.component k C 1).hom_ext
    exact Intertwines.determined (Intertwines.left_unit (P.move g A))
      ((P.move_square g (λ_ A).inv).comp ((P.psi_square g (𝟙_ D) A).comp
        ((P.psiUnit_square g).whiskerR (P.move g A)))) (by simp only [comp_id,id_whiskerRight]; rfl)
  · intro A
    apply (γ.component k C 1).hom_ext
    exact Intertwines.determined (Intertwines.right_unit (P.move g A))
      ((P.move_square g (ρ_ A).inv).comp ((P.psi_square g A (𝟙_ D)).comp
        ((P.psiUnit_square g).whiskerL (P.move g A)))) (by simp only [comp_id,whiskerLeft_id]; rfl)

end Frame

end CatLib.FusionGrading
