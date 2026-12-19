/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:30:23 +08:00
-/
module

public import CatLib.Modular.Transitive.SuperComplement

/-! # Decomposing transitive super-modular categories in arbitrary order -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
attribute [local instance] subBraided subLabels
set_option backward.isDefEq.respectTransparency false
namespace SuperAction
variable (h : SuperAction r)
include h

/-- Every ordering of the factors works. Removing the selected factor
gives exactly the factors of its relative centralizer. -/
theorem remove {A : Sub} {s : Set (Sub)} (fact : SFactorization A s) {P : Sub} (p : P ∈ s) :
    Complementary r A P (A ⊓ P.centralizer) ∧
      SFactorization (A ⊓ P.centralizer) (s \ {P}) := by
  have pair := h.complement (fact.simple _ p).1.le (fact.generate.1 (Set.mem_insert_of_mem _ p))
  refine ⟨pair,?_⟩
  suffices s \ {P} = {Q : Sub | SSimple Q ∧ Q ≤ A ⊓ P.centralizer} by
    rw [this]
    exact h.factors _ pair.base_right
  ext Q
  constructor
  · rintro ⟨q,ne⟩
    exact ⟨fact.simple _ q,le_inf (fact.generate.1 (Set.mem_insert_of_mem _ q))
      (fact.commute q p ne)⟩
  rintro ⟨q,le⟩
  refine ⟨?_,?_⟩
  · rw [h.complete fact]
    exact ⟨q,le.trans inf_le_left⟩
  rintro (e : Q = P)
  subst Q
  exact q.1.not_ge (h.symmetric _ (le.trans inf_le_right))

/-- The n-fold relative tensor product, in any order, terminating at sVec. -/
theorem decomposition {A : Sub} (base : Z ≤ A) :
    ∃! s : Set (Sub), SFactorization A s ∧
      (∀ P ∈ s, Complementary r A P (A ⊓ P.centralizer) ∧
        SFactorization (A ⊓ P.centralizer) (s \ {P})) ∧
      (s = ∅ ↔ A = Z) := by
  obtain ⟨s,f,u₁⟩ := h.unique A base
  refine ⟨s,⟨f,fun _ p => h.remove f p,?_⟩,fun t g => u₁ t g.1⟩
  constructor
  · rintro rfl
    exact le_antisymm (f.generate.2 (by simp [upperBounds])) base
  rintro rfl
  exact Set.eq_empty_of_forall_notMem fun P p =>
    (f.simple P p).1.not_ge (f.generate.1 (Set.mem_insert_of_mem _ p))

end SuperAction
end CatLib.Transitive
