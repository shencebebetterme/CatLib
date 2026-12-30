/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:24:14 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CentralUnits
public import CatLib.FusionCategory.Pointed.InvertibleLabels

/-! # Nondegenerate pointed factors and their centralizers -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "P" => invertibles k C

/-- It suffices to detect each nontrivial invertible by its own monodromy. -/
theorem invertibles_nondegenerate_of_self
    (h : ∀ X : C, IsTensorInvertible X → ¬ Nonempty (X ≅ 𝟙_ C) →
      ∃ z : k, z ^ 2 ≠ 1 ∧ (β_ X X).hom = z • 𝟙 _) :
    IsMugerNondegenerate (P).Category := by
  apply (P).nondegenerate_iff_inf_centralizer.mpr
  refine le_antisymm ?_ (trivial_le _)
  intro i hi
  change i = fusionUnitClass k
  by_contra ne
  have a : IsTensorInvertible i.rep := hi.1
  have b : Centralizes i.rep i.rep := hi.2 _ (((P).simple_rep i).mpr hi.1)
  obtain ⟨z,hz,r⟩ := h i.rep a (fun t => ne ((SimpleClass.eq_fusionUnitClass_iff k).mpr t))
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let := (a.tensor a).simple
  apply hz
  apply smul_left_injective k (id_nonzero (i.rep ⊗ i.rep))
  change (β_ i.rep i.rep).hom ≫ (β_ i.rep i.rep).hom = 𝟙 _ at b
  rw [r,Linear.smul_comp,Category.id_comp,smul_smul,← sq] at b
  exact b.trans (one_smul k _).symm

/-- A nondegenerate maximal pointed subcategory leaves no nontrivial
invertibles in its Müger centralizer. -/
theorem invertibles_centralizer_perfect (nd : IsMugerNondegenerate (P).Category) :
    Subsingleton (Skeleton (P).centralizer.Category)ˣ :=
  (invertibles_centralizer_perfect_iff k).mpr nd

end CatLib.ClosedSimpleClasses
