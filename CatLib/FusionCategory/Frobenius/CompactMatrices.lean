/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:31:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PadicCoefficients
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Bounded finitely generated p-adic matrix groups

The algebraic closure of ℚₚ is not locally compact. Put the entries of
a finite monoid generating set in a single finite extension. The
matrix group and its inverses are then confined to a compact set in
that extension. The closure is a profinite group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set Topology

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "M" => Matrix I I K

theorem finite_coefficients [Group.FG G] (f : G →* M) :
    ∃ E : IntermediateField ℚ_[p] K, FiniteDimensional ℚ_[p] E ∧
      ∀ g i j, f g i j ∈ E := by
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  let := fin.to_subtype
  let A := range fun x : S × I × I => f x.1 x.2.1 x.2.2
  have : Finite A := (finite_range _).to_subtype
  let E := IntermediateField.adjoin ℚ_[p] A
  refine ⟨E,IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral,fun g => ?_⟩
  have hg : g ∈ Submonoid.closure S := gen.symm ▸ Submonoid.mem_top _
  induction hg using Submonoid.closure_induction with
  | mem a h =>
    exact fun i j => IntermediateField.subset_adjoin _ _ ⟨(⟨a,h⟩,i,j),rfl⟩
  | one =>
    intro i j
    rw [map_one,Matrix.one_apply]
    split <;> simp
  | mul a b _ _ ha hb =>
    intro i j
    rw [map_mul,Matrix.mul_apply]
    exact E.sum_mem fun k _ => E.mul_mem (ha i k) (hb k j)

theorem compact_entries [Group.FG G] (f : G →* M)
    (b : ∀ i j, ∃ C : ℝ, ∀ g, ‖f g i j‖ ≤ C) :
    ∃ S : Set K, IsCompact S ∧ ∀ g i j, f g i j ∈ S := by
  obtain ⟨E,_,hE⟩ := finite_coefficients f
  have : ProperSpace E := FiniteDimensional.proper ℚ_[p] E
  choose c hc using b
  obtain ⟨C,hC⟩ := (finite_range fun a : I × I => c a.1 a.2).bddAbove
  refine ⟨(↑) '' Metric.closedBall (0 : E) C,
    (isCompact_closedBall _ _).image continuous_subtype_val,fun g i j =>
    ⟨⟨_,hE g i j⟩,?_,rfl⟩⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (hc i j g).trans (hC (mem_range_self (i,j)))

theorem disconnected_matrices : TotallyDisconnectedSpace Mˣ := by
  have : TotallyDisconnectedSpace M := inferInstanceAs (TotallyDisconnectedSpace (I → I → K))
  exact (totallyDisconnectedSpace_iff _).mpr
    (isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _))

theorem compact_matrix_closure [Group.FG G] (f : G →* M)
    (b : ∀ i j, ∃ C : ℝ, ∀ g, ‖f g i j‖ ≤ C) :
    CompactSpace f.toHomUnits.range.topologicalClosure := by
  obtain ⟨S,hS,h⟩ := compact_entries f b
  have c : IsCompact (S.matrix : Set M) := hS.matrix
  have t := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (c.prod (c.image MulOpposite.opHomeomorph.continuous))
  apply isCompact_iff_compactSpace.mp
  refine t.of_isClosed_subset isClosed_closure (closure_minimal ?_ t.isClosed)
  rintro _ ⟨g,rfl⟩
  exact ⟨h g,⟨f g⁻¹,h _,rfl⟩⟩

end CatLib.Frobenius.External.Companion
