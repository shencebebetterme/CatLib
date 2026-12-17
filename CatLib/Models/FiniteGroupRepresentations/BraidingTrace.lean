/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:11:45 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.BraidingWeights

/-! # Traces of self-crossings and alternating pairings -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory TannakaDuality.FiniteGroup
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G] [Fintype G]
local notation "RepG" => FDRep ℂ G
local notation "L" => Mon.X (functionAlgebra ℂ G)
local notation "B" => Pi.basisFun ℂ G
namespace Crossing
variable (b : SymmetricCategory (FDRep ℂ G)) {V W : FDRep ℂ G}
local notation "br" => SymmetricCategory.toBraidedCategory (self := b)
local notation "A" => support (br)

open Module

/-- A weighted interchange contributes exactly its diagonal weights to the trace. -/
theorem trace_interchange {M ι : Type} [AddCommGroup M] [Module ℂ M] [Fintype ι]
    (d : Basis ι ℂ M) (t : Module.End ℂ (M ⊗[ℂ] M)) (z : ι → ι → ℂ)
    (h : ∀ i j, t (d i ⊗ₜ[ℂ] d j) = z i j • (d j ⊗ₜ[ℂ] d i)) :
    LinearMap.trace ℂ _ t = ∑ i, z i i := by
  let e := d.tensorProduct d
  rw [LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diag_apply, LinearMap.toMatrix_apply, show e (i,i) = _ from
      d.tensorProduct_apply d i i,h, ← d.tensorProduct_apply d i i]
    change e.repr (z i i • e (i,i)) (i,i) = _
    simp
  · intro j _ ne
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, show e (i,j) = _ from
      d.tensorProduct_apply d i j,h, ← d.tensorProduct_apply d j i]
    change e.repr (z i j • e (j,i)) (i,j) = _
    simp [ne]
  · simp

theorem trace_flip (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] :
    LinearMap.trace ℂ _ (TensorProduct.comm ℂ M M).toLinearMap = finrank ℂ M := by
  rw [trace_interchange (Module.finBasis ℂ M) _ (fun _ _ => 1) (by intros; simp)]
  simp

def PositiveTrace : Prop :=
  ∀ V : RepG, LinearMap.trace ℂ _ (cross (br) V V) = finrank ℂ V

theorem sign (x : A) : (perfect b x x : ℂ) = 1 ∨ (perfect b x x : ℂ) = -1 := by
  apply sq_eq_one_iff.mp
  have e : perfect b x x = (perfect b x x)⁻¹ := skew b x x
  rw [sq]
  exact congrArg Units.val ((eq_inv_iff_mul_eq_one.mp e) : perfect b x x * perfect b x x = 1)

theorem alternating (pos : PositiveTrace b) (x : A) : perfect b x x = 1 := by
  obtain ⟨V,v,n,a⟩ := witness (br) x
  let S : Set V := {w | ∃ g : A, Degree (br) g.val (V := V) w}
  have sp : ⊤ ≤ Submodule.span ℂ S := by
    intro w _
    rw [← sum_part (br) (V := V) w]
    refine Submodule.sum_mem _ fun g _ => ?_
    by_cases e : part (br) (V := V) g w = 0
    · rw [e]
      exact Submodule.zero_mem _
    have h := part_degree (br) (V := V) w g
    exact Submodule.subset_span ⟨⟨g,V,_,e,h⟩,h⟩
  have sub : {v} ⊆ S := Set.singleton_subset_iff.mpr ⟨x,a⟩
  have li : LinearIndepOn ℂ id {v} := LinearIndepOn.singleton n
  let d := Basis.extendLe li sub sp
  let := FiniteDimensional.fintypeBasisIndex d
  obtain ⟨i,hi⟩ := Basis.subset_extendLe li sub sp (Set.mem_singleton v)
  choose g hg using fun j => Basis.extendLe_subset li sub sp (Set.mem_range_self (f := d) j)
  have gi : g i = x := by
    apply Subtype.ext
    apply (hg i).unique
    · rw [show d i = v from hi]
      exact a
    · exact d.ne_zero i
  have t := trace_interchange d (cross (br) V V)
    (fun j l => (perfect b (g l) (g j) : ℂ)) (by
      intro j l
      rw [hg j, weight_act b (g j) (hg l), ← TensorProduct.smul_tmul']
      rfl)
  rw [pos V, Module.finrank_eq_card_basis d] at t
  have e : ∑ j, (perfect b (g j) (g j) : ℂ).re = ∑ _j : li.extend sub, (1 : ℝ) := by
    simpa using congrArg Complex.re t.symm
  apply Units.ext
  rcases sign b x with p|p
  · exact p
  exfalso
  apply (ne_of_lt _ ) e
  apply Finset.sum_lt_sum
  · intro j _
    rcases sign b (g j) with q|q <;> simp [q]
  · exact ⟨i, Finset.mem_univ _, by rw [gi,p]; simp⟩

end Crossing
end CatLib.FiniteGroupRepresentations
