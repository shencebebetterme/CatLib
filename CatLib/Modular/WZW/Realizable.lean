/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:57:16 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightHighest
public import CatLib.Modular.WZW.Minuscule
public import CatLib.Modular.WZW.MinusculeCriterion
public import CatLib.Modular.WZW.WeightPivotal

/-! # Existence of simple highest modules by tensor generation

Every label supported on minuscule nodes occurs as an integral highest
weight in a finite-dimensional simple module at the specified WZW
parameter. This applies to every type A label at every level. The same
tensor argument works with any other supply of fundamental modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ} (a : Weight t k)

/-- A minuscule highest vector lies in its actual integral weight space. -/
theorem minuscule_gradedHighest (ha : a.IsMinuscule) :
    GradedHighest a.val (a.minusculeModule ha) (a.minusculeVector ha) := by
  refine ⟨a.minusculeVector_highest ha, a.minusculeVector_ne_zero ha, ?_⟩
  rw [minusculeVector, WeightBasis.proj_basis, ite_eq_left]
  exact funext (a.minusculeOrbit_top ha)

theorem realizable_minuscule (ha : a.IsMinuscule) : Realizable (t.quantumDatum k) a.val :=
  ⟨_, _, a.minuscule_gradedHighest ha⟩

/-- A supply of fundamental modules at the same parameter suffices.
Only nodes in the support of the requested weight are needed. -/
theorem realizable_of_fundamental
    (h : ∀ i, a.val i ≠ 0 → Realizable (t.quantumDatum k) (Pi.single i 1)) :
    Realizable (t.quantumDatum k) a.val := by
  have e : (∑ i, a.val i • (Pi.single i 1 : Fin t.rank → ℕ)) = a.val := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← e]
  apply Realizable.sum
  intro i _
  by_cases hi : a.val i = 0
  · rw [hi, zero_smul]
    exact Realizable.zero _
  · exact (h i hi).nsmul _

theorem comark_le (i : Fin t.rank) (hi : a.val i ≠ 0) : t.comark i ≤ k := by
  refine le_trans ?_ a.property
  exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)).trans
    (Finset.single_le_sum (f := fun j => t.comark j * a.val j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- Dynkin labels supported on nodes with minuscule fundamental weight. -/
def MinusculeSupport : Prop := ∀ i, a.val i ≠ 0 → t.dualMark i = 1

theorem realizable_of_minusculeSupport (h : a.MinusculeSupport) :
    Realizable (t.quantumDatum k) a.val := by
  apply a.realizable_of_fundamental
  intro i hi
  let b : Weight t k := ⟨Pi.single i 1, by
    simpa [DynkinType.level, Pi.single_apply] using a.comark_le i hi⟩
  apply b.realizable_minuscule
  rw [minuscule_iff]
  simp [dualLevel, b, Pi.single_apply, h i hi]

theorem highestVector_ne_zero_of_minusculeSupport (h : a.MinusculeSupport) :
    a.highestVector ≠ 0 :=
  (a.realizable_of_minusculeSupport h).highestVector_ne_zero

/-- A finite simple object retaining the highest-vector relations of the given label. -/
theorem exists_simple_of_realizable (h : Realizable (t.quantumDatum k) a.val) :
    ∃ X : t.WeightModules k, Simple X ∧ ∃ x : X.obj.V, GradedHighest a.val X x :=
  h.simple

variable {n : ℕ} {hn : 1 ≤ n} (b : Weight (.A n hn) k)

theorem minusculeSupport_A : b.MinusculeSupport := by
  intro i _
  simp [DynkinType.dualMark, DynkinType.langlandsDual, DynkinType.mark, DynkinType.comark,
    DynkinType.corootScale, DynkinType.lacing, DynkinType.d]

theorem realizable_A : Realizable ((DynkinType.A n hn).quantumDatum k) b.val :=
  b.realizable_of_minusculeSupport b.minusculeSupport_A

/-- Every type A alcove label has a nonzero universal highest module. -/
theorem highestVector_ne_zero_A : b.highestVector ≠ 0 := b.realizable_A.highestVector_ne_zero

/-- Existence for arbitrary rank, level and highest-weight multiplicities in type A. -/
theorem exists_simple_A :
    ∃ X : (DynkinType.A n hn).WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest b.val X x := b.realizable_A.simple

end CatLib.WZW.Weight
