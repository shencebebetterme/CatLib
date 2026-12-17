/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:53:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactModuleConverse
public import CatLib.TensorCategory.Semisimple.UnitDecomposition

/-! # A faithful action at one object (EGNO 7.12.9–11)

For every simple summand of the unit, choose a module object on which that
summand acts nontrivially. Their finite direct sum detects every nonzero
object of the acting category by the evaluation pairing. Exactness in the
acting variable then gives faithfulness on morphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

include k

/-- A nonzero evaluation to the unit has a nonzero projection to some
simple summand. This detects the acting object at `m`. -/
theorem faithful_actionRight_of_unit_summands {n : ℕ} (V : Fin n → C)
    (simple : ∀ i, Simple (V i)) (e : 𝟙_ C ≅ ⨁ V)
    (m : M) (hm : ∀ i, ¬ IsZero (V i ⊙ₗ m)) : (actionRight C m).Faithful := by
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  apply faithful_of_detects_zero
  intro X z
  by_contra nz
  have ne := (exactPairing_maps_ne_zero X (Xᘁ : C)
    (fun h => nz ((IsZero.iff_id_eq_zero X).mpr h))).2
  have zeroTensor : IsZero ((Xᘁ ⊗ X) ⊙ₗ m) :=
    ((actionLeft M (Xᘁ)).map_isZero z).of_iso (αₗ (Xᘁ : C) X m)
  apply ne
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro i
  rw [zero_comp, zero_comp]
  by_contra nonzero
  let p := (ε_ X (Xᘁ) ≫ e.hom) ≫ biproduct.π V i
  have := simple i
  have : Epi p := epi_of_nonzero_to_simple nonzero
  exact hm i (IsZero.of_epi ((actionRight C m).map p) zeroTensor)

/-- The finite biproduct of witnesses for the summands of the unit is
a single faithful test object. No finiteness of the module category is used. -/
theorem IsFaithfulModuleCategory.exists_faithful_actionRight_of_semisimple_unit
    (hf : IsFaithfulModuleCategory C M) (unit : IsFiniteSemisimple (𝟙_ C)) :
    ∃ m : M, (actionRight C m).Faithful := by
  obtain ⟨n, V, simple, ⟨e⟩⟩ := unit
  have ex (i : Fin n) : ∃ m : M, ¬ IsZero (V i ⊙ₗ m) := by
    have := simple i
    exact hf (V i) ⟨⟨biproduct.ι V i ≫ e.inv, e.hom ≫ biproduct.π V i, by simp⟩⟩
  choose W hW using ex
  refine ⟨⨁ W, faithful_actionRight_of_unit_summands k V simple e _ ?_⟩
  intro i z
  exact hW i (IsZero.of_mono ((actionLeft M (V i)).map (biproduct.ι W i)) z)

variable [MultiringCategory k C]

/-- EGNO 7.12.9. A faithful module category admits a single object `m`
such that the functor `X ↦ X ⊙ m` is faithful. -/
theorem IsFaithfulModuleCategory.exists_faithful_actionRight (hf : IsFaithfulModuleCategory C M) :
    ∃ m : M, (actionRight C m).Faithful := by
  obtain ⟨n, V, simple, _, e⟩ := MultiringCategory.tensorUnit_decomposition (C := C) k
  exact hf.exists_faithful_actionRight_of_semisimple_unit k ⟨n, V, simple, e⟩

/-- Testing the simple summands of the unit is equivalent to requiring
every nonzero object of the acting category to act nontrivially. -/
theorem isFaithfulModuleCategory_iff_nonzero_action :
    IsFaithfulModuleCategory C M ↔ ∀ X : C, ¬ IsZero X → ∃ m : M, ¬ IsZero (X ⊙ₗ m) := by
  constructor
  · intro hf X nz
    obtain ⟨m, faithful⟩ := hf.exists_faithful_actionRight k
    refine ⟨m, fun z => nz ((IsZero.iff_id_eq_zero X).mpr ?_)⟩
    exact (actionRight C m).map_injective (z.eq_of_src _ _)
  · intro test U _ _
    exact test U (Simple.not_isZero U)

/-- The corresponding characterization by a single faithful functor. -/
theorem isFaithfulModuleCategory_iff_exists_faithful_actionRight :
    IsFaithfulModuleCategory C M ↔ ∃ m : M, (actionRight C m).Faithful := by
  refine ⟨IsFaithfulModuleCategory.exists_faithful_actionRight k, ?_⟩
  rintro ⟨m, faithful⟩ U _ _
  refine ⟨m, fun z => Simple.not_isZero U ((IsZero.iff_id_eq_zero U).mpr ?_)⟩
  exact (actionRight C m).map_injective (z.eq_of_src _ _)

end CatLib
