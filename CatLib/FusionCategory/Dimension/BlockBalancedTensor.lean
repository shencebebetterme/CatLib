/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:16:27 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockTraceFunctional
public import CatLib.TensorCategory.Pivotal.PairedTrace

/-! # Balanced tensor products measured at the unit

Closing an endomorphism of a tensor product in either order gives the same
diagram. For simple factors Schur's lemma reduces a partial closure to a
scalar multiple of the identity, so balance tested by any functional on
the endomorphisms of the unit passes to the product.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.BlockMorita
open FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [MultifusionCategory k C]
    (l : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k)

/-- Equality of the two measured scalar dimensions of a chosen lift. -/
def MeasuredBalanced {X : C} (s : X ≅ (doubleDual C).obj X) : Prop :=
  measuredTrace k l X s.hom = measuredTrace k l (Xᘁ : C) (rightAdjointMate s.inv)

omit [IsAlgClosed k] in
theorem MeasuredBalanced.dual {X : C} {s : X ≅ (doubleDual C).obj X} (hs : MeasuredBalanced k l s) :
    MeasuredBalanced k l (dualIso s).symm := by
  change l (leftQuantumTrace (rightAdjointMate s.inv)).asHom = l (leftQuantumTrace ((doubleDual C).map s.hom)).asHom
  exact hs.symm.trans (congrArg (fun e : End (𝟙_ C) => l e.asHom) (by simpa using leftQuantumTrace_cyclic s.hom (𝟙 _)))

private theorem closure_eq {X : C} [Simple X] (x : X ≅ (doubleDual C).obj X)
    (hx : MeasuredBalanced k l x) (f : X ⟶ X) :
    l (η_ X (Xᘁ) ≫ f ▷ (Xᘁ : C) ≫ bidualCap x) = l (bidualCup x ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ)) := by
  have hl := leftQuantumTrace_eq_closure x (𝟙 X)
  have hr := dualQuantumTrace_eq_closure x (𝟙 X)
  simp only [rightAdjointMate_id, Category.id_comp, id_whiskerRight, whiskerLeft_id] at hl hr
  have h := (congrArg l hl).symm.trans (hx.trans (congrArg l hr))
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id k f
  rw [← hc]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, id_whiskerRight, whiskerLeft_id, Category.id_comp, map_smul, h]

/-- The two measured traces agree on every endomorphism of a tensor
product of two measured-balanced simples. -/
theorem measured_tensor_balanced {X Y : C} [Simple X] [Simple Y]
    (x : X ≅ (doubleDual C).obj X) (y : Y ≅ (doubleDual C).obj Y)
    (hx : MeasuredBalanced k l x) (hy : MeasuredBalanced k l y) (f : X ⊗ Y ⟶ X ⊗ Y) :
    let t := (x ⊗ᵢ y) ≪≫ doubleDualTensor X Y
    l (leftQuantumTrace (f ≫ t.hom)).asHom = l (leftQuantumTrace (fᘁ ≫ t.invᘁ)).asHom := by
  dsimp only
  rw [tensorLeftClosure, tensorRightClosure, closure_eq k l x hx, ← closure_eq k l y hy]
  exact congrArg l (partialTrace_interchange _ _ _ _ f)

end CatLib.BlockMorita
