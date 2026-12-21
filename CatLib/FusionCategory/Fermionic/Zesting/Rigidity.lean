/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:30:07 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Fibers
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-! # Rigidity from the even component and the odd unit retract -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] {f : C} (hf : IsFermion f)
namespace Piece
local notation "P" => Piece hf


def even (X : C) (h : ScalarMonodromy (1 : ℂˣ) f X) : Piece hf := ⟨false,X,h⟩

@[instance_reducible] def pairing (X : C) (h : ScalarMonodromy (1 : ℂˣ) f X) :
    ExactPairing (even hf X h) (even hf (Xᘁ : C) (by
      simpa using (h.dual_right (D := (Xᘁ : C))))) where
  coevaluation' := lift (η_ X (Xᘁ : C))
  evaluation' := lift (ε_ X (Xᘁ : C))
  coevaluation_evaluation' := by
    apply ext
    change ((𝟙 (Xᘁ : C) ⊗ₘ η_ X (Xᘁ : C)) ≫ 𝟙 _) ≫ (α_ (Xᘁ : C) X (Xᘁ : C)).inv ≫
      ((ε_ X (Xᘁ : C) ⊗ₘ 𝟙 (Xᘁ : C)) ≫ 𝟙 _) = (ρ_ _).hom ≫ (λ_ _).inv
    rw [Category.comp_id,Category.comp_id,id_tensorHom,tensorHom_id]
    exact ExactPairing.coevaluation_evaluation _ _
  evaluation_coevaluation' := by
    apply ext
    change ((η_ X (Xᘁ : C) ⊗ₘ 𝟙 X) ≫ 𝟙 _) ≫ (α_ X (Xᘁ : C) X).hom ≫
      ((𝟙 X ⊗ₘ ε_ X (Xᘁ : C)) ≫ 𝟙 _) = (λ_ _).hom ≫ (ρ_ _).inv
    rw [Category.comp_id,Category.comp_id,id_tensorHom,tensorHom_id]
    exact ExactPairing.evaluation_coevaluation _ _

@[instance_reducible] def neutralDual (X : Piece hf) (h : deg hf X = 1) : HasRightDual X := by
  obtain ⟨a,X,p⟩ := X
  cases a
  · exact { rightDual := _, exact := pairing hf X p }
  exact ((by decide : tag true ≠ 1) h).elim

theorem cover (nd : IsMugerNondegenerate C) (g : Group) :
    ∃ B U : P, deg hf B = g⁻¹ ∧ deg hf U = g ∧ Nonempty (Retract (𝟙_ P) (B ⊗ U)) := by
  rcases (show ∀ g : Group, g = 1 ∨ g = tag true by decide) g with rfl|rfl
  · exact ⟨𝟙_ P,𝟙_ P,inv_one.symm,rfl,⟨Retract.ofIso (λ_ _).symm⟩⟩
  obtain ⟨i,h⟩ := exists_odd hf nd
  let X := i.rep
  have m : ScalarMonodromy (1 : ℂˣ) f f := by
    apply ScalarMonodromy.one_iff.mpr
    change (β_ f f).hom ≫ (β_ f f).hom = _
    simp [hf.crossing]
  have u : ScalarMonodromy (-1 : ℂˣ) f (Xᘁ ⊗ f) := by
    simpa using ((h.dual_right (D := (Xᘁ : C))).tensor_right m)
  let r := FusionCategory.tensorDualRetract ℂ X f (id_nonzero i.rep)
  let p := (Retract.ofIso hf.square.some.symm).trans (r.map (tensorLeft f))
  refine ⟨⟨true,X,h⟩,⟨true,Xᘁ ⊗ f,u⟩,show tag true = (tag true)⁻¹ by decide,rfl,?_⟩
  exact ⟨⟨lift p.i,lift p.r,ext p.retract⟩⟩

theorem scalars : Function.Bijective (algebraMap ℂ (End (𝟙_ P))) :=
  (bijective_algebraMap_end_map_iff ℂ (forget hf) (ff hf) _).mp
    (IsTensorCategory.unit_scalars (k := ℂ) (C := C))

def system (nd : IsMugerNondegenerate C) : HomogeneousSystem ℂ Group (Piece hf) where
  degree := deg hf
  mul := mul hf
  orthogonal := orthogonal hf
  models := by
    let := SimpleClass.fintype ℂ C
    exact models hf
  unit := scalars hf
  right := neutralDual hf
  left X h := by
    let := neutralDual hf X h
    exact hasLeftDualOfHasRightDual
  cover := cover hf nd

end Piece
end CatLib.Fermionic.Zest