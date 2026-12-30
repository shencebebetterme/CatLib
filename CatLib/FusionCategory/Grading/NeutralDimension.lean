/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 12:09:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DegreeSupport
public import CatLib.FusionCategory.GradedComponents
public import CatLib.TensorCategory.Crossed.Faithful
import CatLib.FusionCategory.EssentialImage

/-! # Frobenius–Perron dimension of the neutral component -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] neutralFusionCategory

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "B" => γ.Component 1

/-- The FP dimension computed inside the neutral component agrees with the
sum over neutral simple labels in the ambient category. -/
theorem globalFPDim_neutral_eq : fusionGlobalFPDim (C := B) k = γ.neutralClasses.fpDim := by
  let := SimpleClass.fintype k B
  let I := (γ.component k C 1).ι
  let ff := Functor.FullyFaithful.ofFullyFaithful I
  have eq : FusionImage.classes k I ff = γ.neutralClasses := by
    apply SetLike.ext
    intro i
    change I.essImage i.rep ↔ γ.degree i = 1
    rw [← γ.component_simple_rep]
    exact ⟨fun ⟨Y,⟨e⟩⟩ => (γ.component k C 1).prop_of_iso e Y.property,
      fun h => ⟨⟨_,h⟩,⟨Iso.refl _⟩⟩⟩
  rw [← eq, FusionImage.fpDim]

/-- The Frobenius–Perron index of the neutral component is the size of
the support. Faithfulness of the original grading is unnecessary. -/
theorem globalFPDim_eq_card_support_mul :
    fusionGlobalFPDim (C := C) k =
      Nat.card γ.support * fusionGlobalFPDim (C := γ.Component 1) k := by
  let := Fintype.ofFinite γ.support
  rw [Nat.card_eq_fintype_card, γ.globalFPDim_neutral_eq, ← γ.onSupport_neutral]
  exact γ.onSupport.faithful_iff_fpDim.mp γ.onSupport_faithful

end CatLib.FusionGrading
