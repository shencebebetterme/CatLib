/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:58:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSeries
public import CatLib.FusionRing.Grading.FaithfulClasses
public import CatLib.FusionCategory.GradedComponents

/-!
# Factorization of gradings through a faithful grading

Inclusion of neutral components detects containment of the kernels in the
universal grading group. In particular, for a fixed faithful grading, the
gradings that factor through it are exactly those trivial on its neutral
component.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k G H C : Type*} [Field k] [IsAlgClosed k] [Group G] [Group H]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G) (δ : FusionGrading k C H)

local notation "B" => fusionPositiveBasis (C := C) k
local notation "U" => fusionUniversalGradingGroup k C
local notation "u" => fusionUniversalGrading k C

/-- Every object homogeneous for the universal grading remains homogeneous
under the canonical homomorphism. -/
theorem component_lift (g : U) (X : C) (h : (u).component k C g X) :
    γ.component k C (γ.lift (B) g) X := by
  intro i hi
  rw [← h i hi]
  exact (γ.lift_degree (B) i).symm

/-- The order relation on neutral components is the order on kernels
in the universal grading group. -/
theorem lift_ker_le_iff_neutral_le :
    (γ.lift (B)).ker ≤ (δ.lift (B)).ker ↔ γ.component k C 1 ≤ δ.component k C 1 := by
  rw [γ.lift_ker_le_iff (B) δ (fusionUniversalGrading_faithful k C)]
  exact ⟨fun h _ hx i hi => h i (hx i hi),fun h i hi =>
    (δ.component_simple_rep 1 i).mp (h _ ((γ.component_simple_rep 1 i).mpr hi))⟩

/-- Faithfulness of the first grading suffices for unique factorization.
The second group may be arbitrarily large. -/
theorem factor_iff_neutral_le (hf : γ.IsFaithful) :
    (∃! φ : G →* H, ∀ i, φ (γ.degree i) = δ.degree i) ↔
      γ.component k C 1 ≤ δ.component k C 1 :=
  (γ.factor_iff_ker_le (B) δ hf).trans (γ.lift_ker_le_iff_neutral_le δ)

/-- The canonical homomorphism is injective precisely when the neutral
component is the adjoint subcategory. -/
theorem lift_injective_iff :
    Function.Injective (γ.lift (B)) ↔ γ.component k C 1 = adjointSubcategory ⊤ := by
  rw [← fusionUniversalGrading_neutral k C]
  constructor
  · intro inj
    apply le_antisymm
    · intro X h i hi
      exact inj (((γ.lift_degree (B) i).trans (h i hi)).trans (map_one _).symm)
    · rw [fusionUniversalGrading_neutral k C]
      exact γ.adjoint_le_neutral k C
  · intro eq
    apply (injective_iff_map_eq_one _).mpr
    intro g hg
    obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k C g
    apply ((u).component_simple_rep 1 i).mp
    rw [← eq,γ.component_simple_rep]
    exact (γ.lift_degree (B) i).symm.trans hg

end CatLib.FusionGrading
