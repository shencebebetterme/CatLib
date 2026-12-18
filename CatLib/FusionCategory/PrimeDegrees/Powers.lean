/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:53:31 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.OrbitDimension
public import CatLib.FusionCategory.Core.SolvableTower
public import CatLib.FusionCategory.Core.Solvability
public import CatLib.FusionCategory.Core.Nondegenerate
public import CatLib.FusionCategory.Braid.AdjointTriple

/-! # Common prime divisors and transparent stabilizers -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDegrees
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open ClosedSimpleClasses FusionSeries
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 950000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type (u+1)} [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C] {p : ℕ}

def Powers (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [FusionCategory k C] (p : ℕ) : Prop :=
  ∀ i : SimpleClass C, ∃ a : ℕ, fusionFPDim k i.rep = ((p ^ a : ℕ) : ℝ)

omit [CharZero k] in
theorem Powers.simple (s : Powers k C p) (X : C) [Simple X] :
    ∃ a : ℕ, fusionFPDim k X = ((p ^ a : ℕ) : ℝ) := by
  rw [← fusionFPDim_iso k (SimpleClass.repOfIso X)]
  exact s _

variable [Fintype (SimpleClass C)]

omit [CharZero k] in
theorem Powers.sub (s : Powers k C p) (S : ClosedSimpleClasses k C) :
    Powers k S.Category p := by
  intro i
  let := S.simple_underlying i.rep
  rw [S.fpDim_obj]
  exact s.simple _

omit [CharZero k] in
theorem stabilizer_of_common (hp : p.Prime) (d : SimpleClass C → ℕ)
    (hd : ∀ i, fusionFPDim k i.rep = d i)
    (div : ∀ i : SimpleClass C, ¬ IsTensorInvertible i.rep → p ∣ d i)
    {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep) :
    leftStabilizer k i.rep ≠ ⊥ := by
  obtain ⟨g,hg,_,ne,occ⟩ := CommonDivisor.exists_neutral d hd hp.one_lt div hi
  have fix : (leftStabilizer k i.rep).mem g := by
    refine ⟨hg,(invertible_occurs_dual_iff k hg i).mp ?_⟩
    change (fusionBasedRingData k).coeff i (fusionDualClass k i) g ≠ 0
    unfold PositiveBasis.coeff
    rw [show (fusionBasedRingData k).basis i * (fusionBasedRingData k).basis (fusionDualClass k i) =
      _ from fusionClassBasis_comm k _ _]
    exact occ
  intro eq
  rw [eq,bottom_eq_trivial] at fix
  exact ne fix

omit [CharZero k] in
theorem Powers.stabilizer (s : Powers k C p) (hp : p.Prime)
    {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep) :
    leftStabilizer k i.rep ≠ ⊥ := by
  choose a ha using s
  have div (j : SimpleClass C) (hj : ¬ IsTensorInvertible j.rep) : p ∣ p ^ a j := by
    apply dvd_pow_self
    intro e
    exact hj (tensorInvertible_of_fusionFPDim_sq k j (by rw [ha,e,pow_zero,Nat.cast_one,one_pow]))
  exact stabilizer_of_common hp (fun j => p ^ a j) ha div hi

theorem Powers.transparent (s : Powers k C p) (hp : p.Prime)
    (np : ¬ IsPointedTensorCategory (C := C))
    (all : (fusionUniversalGrading k C).neutralClasses = ⊤) :
    ∃ T : ClosedSimpleClasses k C, T ≠ ⊥ ∧ T.Tannakian ∧ T ≤ invertibles k C ∧
      T ≤ (⊤ : ClosedSimpleClasses k C).centralizer := by
  have tr : invertibles k C ≤ (⊤ : ClosedSimpleClasses k C).centralizer := by
    apply (le_centralizer_iff ..).mpr
    have eq : (fusionUniversalGrading k C).neutralClasses = (⊤ : ClosedSimpleClasses k C).adjoint := by
      apply le_antisymm <;> apply (property_le_iff ..).mp <;>
        rw [property_adjoint,property_top,← fusionUniversalGrading_neutral k C] <;> exact le_rfl
    exact (all.symm.trans eq).le.trans adjoint_le_pointed_centralizer
  have ex : ∃ i : SimpleClass C, ¬ IsTensorInvertible i.rep := by
    by_contra! t
    exact np (fun X _ => (t (SimpleClass.of X)).of_iso (SimpleClass.repOfIso X))
  obtain ⟨i,hi⟩ := ex
  let T := leftStabilizer k i.rep
  have le : T ≤ invertibles k C := fun _ h => h.1
  have z := le.trans tr
  exact ⟨T,s.stabilizer hp hi,tannakian_of_stabilizer T
    (z.trans (centralizer_antitone le_top)) i (fun _ h => z h _ (by rw [property_top]; trivial))
    (fun _ h => h.2),le,z⟩

end CatLib.PrimeDegrees
