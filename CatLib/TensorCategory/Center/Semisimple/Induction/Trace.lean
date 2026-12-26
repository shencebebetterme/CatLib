/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Semisimple.Induction.Retract
public import CatLib.TensorCategory.SphericalFusion

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# Traces on induced objects

The trace of an endomorphism of an induced object is the weighted sum of the dimensions of the
family times the trace of the compression of the endomorphism to the object induced from.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace CatLib.FusionCategory.Center
open CategoryTheory.Center

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalStructure C] [HasScalarEnd k (𝟙_ C)]

/-- The trace of a conjugation at `W` is the dimension of `W` times the trace. -/
theorem endScalar_catTrace_conjBraiding {Y : Center C} (g : Y.1 ⟶ Y.1) (W : C) :
    endScalar k (ChosenPivotal.leftTrace (conjBraiding g W)) = qdim k W * endScalar k (ChosenPivotal.leftTrace g) := by
  have hc : W ◁ ChosenPivotal.leftTrace g = (ρ_ W).hom ≫ (λ_ W).inv ≫ ChosenPivotal.leftTrace g ▷ W ≫
      (λ_ W).hom ≫ (ρ_ W).inv := by
    obtain ⟨c, hc⟩ : ∃ c : k, ChosenPivotal.leftTrace g = c • 𝟙 (𝟙_ C) := ⟨_, (HasScalarEnd.smul_id _).symm⟩
    simp [hc]
  rw [conjBraiding, ChosenPivotal.leftTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← id_tensorHom, catTrace_tensor _ _ hc, HasScalarEnd.map_comp, catTrace_id, qdim]
  exact mul_comm _ _

variable {ι : Type w} [Fintype ι] {s : ι → C}

/-- The trace of an average. -/
theorem endScalar_catTrace_average (δ : ι → k) {Y : Center C} (g : Y.1 ⟶ Y.1) :
    endScalar k (ChosenPivotal.leftTrace (average s (fun j => ChosenPivotal.pivotalIso (s j)) δ g)) =
      (∑ j, δ j * qdim k (s j)) * endScalar k (ChosenPivotal.leftTrace g) := by
  simp only [average, loopVia_pivotalIso]
  rw [endScalar_catTrace_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ChosenPivotal.leftTrace_smul, ← catTrace_tensor_eq, endScalar_smul, endScalar_catTrace_conjBraiding,
    mul_assoc]

variable {h : IsSplittingFamily k s} {u : ι} {e : s u ≅ 𝟙_ C} {δ : ι → k} {X : C}
  {Y : Center C} {i : X ⟶ Y.1} {p : Y.1 ⟶ X}

/-- The trace of an endomorphism of an induced object. -/
theorem IsInduced.endScalar_catTrace
    (H : IsInduced h e (fun j => ChosenPivotal.pivotalIso (s j)) δ X Y i p) (f : Y ⟶ Y) :
    endScalar k (ChosenPivotal.leftTrace f.f) =
      (∑ j, δ j * qdim k (s j)) * endScalar k (ChosenPivotal.leftTrace (i ≫ f.f ≫ p)) := by
  conv_lhs => rw [← H.average_incl_comp f]
  rw [endScalar_catTrace_average, ChosenPivotal.leftTrace_comp_comm, Category.assoc]

end CatLib.FusionCategory.Center
