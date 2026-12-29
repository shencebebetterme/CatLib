/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:30:38 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointModels
public import CatLib.Modular.BalancedEntries

/-! # Joint matrix test for the adjoint SU(3) rule at level four

The inverse diagonal at either member of the dual pair determines the
primitive seventh root. The dimensions, twists and all Hopf links can
then be checked without selecting a Galois automorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace AdjointThreeFour

/-- Dimensions in the native order, with the dual pair last. -/
def dimensionVector (z : ℂ) : Fin 5 → ℂ :=
  let x := 1 + z + z⁻¹
  ![1,x ^ 2 - 1,x ^ 2 - x,x,x]

theorem dimensionVector_eq {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {p : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ p = rule) (r : RibbonStructure C)
    (i : Fin 5) :
    ribbonSimpleDimension r (p i) = dimensionVector (twistScalar ℂ r (p 3)) i := by
  obtain ⟨a,b,_⟩ := dimensions h r
  fin_cases i
  · change ribbonSimpleDimension r (p 0) = 1
    rw [unit h]
    exact ribbonDimension_vacuum_over ℂ r
  · exact a.trans (by rw [dim h r]; rfl)
  · exact b.trans (by rw [dim h r]; rfl)
  · exact dim h r
  · exact (dim_four h r).trans (dim h r)

end AdjointThreeFour

namespace ModularDatum
open AdjointThreeFour
variable {I : Type*} {e : Fin 5 ≃ I} {S : Matrix I I ℂ} {T : I → ℂ}

/-- The numerical test on a proposed pair in the adjoint numbering. -/
def AdjointThreeEntries (e : Fin 5 ≃ I) (S : Matrix I I ℂ) (T : I → ℂ) : Prop :=
  let z := (T (e 3))⁻¹
  IsPrimitiveRoot z 7 ∧ BalancedEntries rule e S T (dimensionVector z) (fun i => z ^ degree i)

theorem AdjointThreeEntries.of_table {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (r : RibbonStructure C) (f : I ≃ SimpleClass C)
    (tab : categoryTable ℂ (e.trans f) = rule)
    (hs : ∀ i j, r.sMatrix ℂ (f i) (f j) = S i j)
    (ht : ∀ i, twistScalar ℂ r (f i) = (T i)⁻¹) :
    AdjointThreeEntries e S T := by
  unfold AdjointThreeEntries
  dsimp only
  rw [← ht]
  exact ⟨primitive tab r, BalancedEntries.of_table r f tab (dimensionVector_eq tab r)
    (phases tab r).2 hs ht⟩

variable [Fintype I] [DecidableEq I]

theorem AdjointThreeEntries.realizes (h : AdjointThreeEntries e S T) :
    JointRealizable (e 0) S T ∧
      ∀ i j m, matrixMultiplicity (e 0) S (e i) (e j) (e m) = (rule i j m : ℂ) := by
  obtain ⟨σ,hσ⟩ := AdjointThreeFour.realizes h.1
  let M := model σ.toRingEquiv
  let := BraidedFusionCategory.ofExisting ℂ M.C
  have he : twistScalar ℂ M.ribbon (M.labels 3) = (T (e 3))⁻¹ := hσ
  apply h.2.realizes laws M.ribbon (prime M.table_eq M.ribbon).1 M.labels M.table_eq
  · intro i
    rw [dimensionVector_eq M.table_eq,he]
  · intro i
    rw [(phases M.table_eq M.ribbon).2 i,he]

/-- Exact simultaneous test with the fusion coefficients read off from S. -/
theorem jointRealizable_adjointThree_iff :
    (JointRealizable (e 0) S T ∧
      ∀ i j m, matrixMultiplicity (e 0) S (e i) (e j) (e m) = (rule i j m : ℂ)) ↔
    AdjointThreeEntries e S T := by
  refine ⟨?_,AdjointThreeEntries.realizes⟩
  rintro ⟨⟨C,c,b,r,f,hm,hu,hs,ht⟩,hN⟩
  exact AdjointThreeEntries.of_table r f ((matrixMultiplicity_iff_table r hm f hu hs e _).mp hN) hs ht

end ModularDatum
end CatLib
