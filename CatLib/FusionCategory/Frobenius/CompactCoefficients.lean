/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:44:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArithmeticCoefficients
import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # A finite field of coefficients for any compact group

A continuous matrix representation over the algebraic closure of the
p-adics takes values in a finite extension. Approximate matrices from
a countable set and apply Krasner's lemma entry by entry. Baire category
gives a common field on an open set. Finitely many translates finish
the proof, without topological finite generation of the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set Filter Topology IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p

private theorem krasner_nhds (x : K) :
    ∀ᶠ y in 𝓝 x, x ∈ ℚ_[p]⟮y⟯ := by
  classical
  let F := ((minpoly ℚ_[p] x).aroots K).toFinset
  have d : ∀ᶠ y in 𝓝 x, ∀ z ∈ F, x ≠ z → ‖x - y‖ < ‖x - z‖ := by
    refine (Finset.eventually_all F).mpr (fun z _ => ?_)
    by_cases e : x = z
    · exact Eventually.of_forall fun _ h => (h e).elim
    have t : Continuous fun y => ‖x - y‖ := (continuous_const.sub continuous_id).norm
    have q : ‖x - x‖ < ‖x - z‖ := by rw [sub_self,norm_zero]; exact norm_sub_pos_iff.mpr e
    exact (t.continuousAt.eventually (gt_mem_nhds q)).mono fun _ h _ => h
  filter_upwards [d] with y hy
  refine IsKrasner.krasner (Algebra.IsSeparable.isSeparable ℚ_[p] x)
    (IsAlgClosed.splits _) (Algebra.IsIntegral.isIntegral _) (fun z hz => hy z ?_)
  exact Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),hz.aeval_eq_zero⟩)

variable {G I : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I K

private def entries (m : M) := Set.range (fun a : I × I => m a.1 a.2)

private theorem open_field [BaireSpace G] [CompactSpace G]
    {f : G →* M} (c : Continuous f) :
    ∃ E : IntermediateField ℚ_[p] K, FiniteDimensional ℚ_[p] E ∧
      ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ ∀ g ∈ U, ∀ i j, f g i j ∈ E := by
  have : TopologicalSpace.PseudoMetrizableSpace M :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (I → I → K))
  obtain ⟨D,hD,d⟩ := (isCompact_range c).isSeparable
  have := hD.to_subtype
  let E (m : D) := IntermediateField.adjoin ℚ_[p] (entries m.val)
  have fin (m : D) : FiniteDimensional ℚ_[p] (E m) := by
    have : Finite (entries m.val) := (finite_range _).to_subtype
    exact finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let U (m : D) := {g : G | ∀ i j, f g i j ∈ E m}
  have cl (m : D) : IsClosed (U m) := by
    have : FiniteDimensional ℚ_[p] (E m).toSubalgebra.toSubmodule := fin m
    have closed : IsClosed (E m : Set K) :=
      (E m).toSubalgebra.toSubmodule.closed_of_finiteDimensional
    simp only [U,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => closed.preimage (c.matrix_elem i j)
  have cover : ⋃ m, U m = univ := by
    apply eq_univ_of_forall
    intro g
    have a : ∀ᶠ m : M in 𝓝 (f g), ∀ i j, f g i j ∈ ℚ_[p]⟮m i j⟯ := by
      refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
      exact ((continuous_id (X := M)).matrix_elem i j).continuousAt.eventually
        (krasner_nhds (f g i j))
    obtain ⟨m,hm,h⟩ := ((mem_closure_iff_frequently.mp (d (mem_range_self g))).and_eventually a).exists
    refine mem_iUnion.mpr ⟨⟨m,hm⟩,fun i j => ?_⟩
    exact adjoin.mono ℚ_[p] _ (entries m) (singleton_subset_iff.mpr
      (show m i j ∈ entries m from ⟨(i,j),rfl⟩)) (h i j)
  obtain ⟨m,hm⟩ := nonempty_interior_of_iUnion_of_closed cl cover
  exact ⟨E m,fin m,interior (U m),isOpen_interior,hm,fun _ h => interior_subset h⟩

/-- A compact group needs only one finite extension for all of its matrices. -/
theorem finite_coefficients_compact [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
    {f : G →* M} (c : Continuous f) :
    ∃ E : IntermediateField ℚ_[p] K, FiniteDimensional ℚ_[p] E ∧
      ∀ g i j, f g i j ∈ E := by
  obtain ⟨E,fin,U,o,⟨x,hx⟩,h⟩ := open_field c
  let W (b : G) : Set G := {a | b⁻¹ * a ∈ U}
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover W
    (fun b => o.preimage (continuous_const.mul continuous_id)) (by
      intro y _
      exact mem_iUnion.mpr ⟨y * x⁻¹,show (y*x⁻¹)⁻¹ * y ∈ U by
        rwa [mul_inv_rev,inv_inv,inv_mul_cancel_right]⟩)
  let A := Set.range fun a : t × I × I => f a.1 a.2.1 a.2.2
  have : Finite A := (finite_range _).to_subtype
  let L := IntermediateField.adjoin ℚ_[p] A
  have : FiniteDimensional ℚ_[p] L := finiteDimensional_adjoin
    fun z _ => Algebra.IsIntegral.isIntegral z
  refine ⟨L ⊔ E, IntermediateField.finiteDimensional_sup L E,fun g i j => ?_⟩
  obtain ⟨b,hb,bg⟩ := mem_iUnion₂.mp (ht (mem_univ g))
  rw [← mul_inv_cancel_left b g,map_mul,Matrix.mul_apply]
  refine IntermediateField.sum_mem _ (fun k _ => IntermediateField.mul_mem _ ?_ ?_)
  · exact (show L ≤ L ⊔ E from le_sup_left) (subset_adjoin _ _ ⟨(⟨b,hb⟩,i,k),rfl⟩)
  · exact (show E ≤ L ⊔ E from le_sup_right) (h _ bg k j)

end CatLib.Frobenius.External.Companion
