/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:35:34 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.BlockLeft
public import CatLib.CategoryTheory.Abelian.ProjectiveCoverSums

/-! # Identification of the principal block and its relative cover map (FGS 5.4–5.5)
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra YetterDrinfeld
open scoped RingTheory.LinearMap ModuleCat
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "T" => FiniteModuleRep k (B)
local notation "l₀" => (Algebra.TensorProduct.includeLeft : H →ₐ[k] B)
local notation "δ₀" => Bialgebra.comulAlgHom k H
local notation "U" => restrict k (δ₀)
local notation "J" => FiniteModuleRep.unit k H
local notation "I" => FiniteModuleRep.unit k (B)
local notation "A" => regularBimodule k H
local notation "Q" => (restrict k (l₀))
local notation "E" => augmentation k H
open Module
variable {X : FiniteModuleRep k (H ⊗[k] H)}
  (r : Retract X (regularBimodule k H))
local notation "X₀" => CategoryTheory.Functor.obj (Q) X

variable {P : FiniteModuleRep k H} {p : P ⟶ FiniteModuleRep.unit k H}
  (hp : IsProjectiveCover p)

include hp
/-- The block contains the projective cover of the trivial module
as a left summand exactly when the counit is nonzero on the block. -/
theorem principal_iff :
    Nonempty (Retract P (X₀)) ↔ r.i ≫ E ≠ 0 := by
  let : Simple (J) := RingCategory.simpleUnit k (C := FiniteModuleRep k H)
  let := hp.epi
  let := hp.projective
  rw [← left_nonzero]
  constructor
  · rintro ⟨s⟩ e
    obtain ⟨c, h⟩ := left_part_scalar k H r (s.r ≫ p)
    have z : p = 0 := by rw [← s.retract_assoc p, ← h, e, smul_zero, comp_zero]
    exact CategoryTheory.id_nonzero (J) ((cancel_epi p).mp (by rw [z, zero_comp, zero_comp]))
  · intro ne
    obtain ⟨f, hf, _⟩ := hp.factors _ (left_projective k H r) (epi_of_nonzero_to_simple ne)
    exact ⟨⟨Projective.factorThru (𝟙 P) f, f, Projective.factorThru_comp _ _⟩⟩

/-- FGS Proposition 5.5 for the block in the paper's definition. -/
theorem principal_cover (ind : Indecomposable X) (s : Nonempty (Retract P (X₀))) :
    IsRelativeCover (U) (r.i ≫ E) :=
  (block_cover_iff k H r).mpr ⟨ind, (principal_iff k H r hp).mp s⟩

include r in
/-- Both cases of FGS Lemma 5.4. The spanning map in the first case
is `r.i ≫ augmentation k H`, by `block_scalar`. -/
theorem block_dimension (ind : Indecomposable X) :
    (Nonempty (Retract P (X₀)) → finrank k (X ⟶ I) = 1) ∧
    (¬ Nonempty (Retract P (X₀)) → ∀ f : X ⟶ I, f = 0) := by
  rw [principal_iff k H r hp, not_ne_iff]
  refine ⟨block_rank k H r ind, fun hz f => ?_⟩
  obtain ⟨c, rfl⟩ := block_scalar k H r f
  rw [hz, smul_zero]

theorem exists_principal :
    ∃ (X : T) (r : Retract X (A)),
      Indecomposable X ∧ Nonempty (Retract P ((Q).obj X)) ∧ IsRelativeCover (U) (r.i ≫ E) := by
  obtain ⟨X, s, hs⟩ := exists_block_cover k H
  obtain ⟨i, n⟩ := (block_cover_iff k H s).mp hs
  exact ⟨X, s, i, (principal_iff k H s hp).mpr n, hs⟩

end Diagonal

end CatLib.FiniteModuleRep
