/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:25:43 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.CrossingMatrix

/-! # Recoupling over occupied multiplicity slots

Rewriting the associator in this form makes both sides of each
hexagon sums over genuine paths, without padding by zero entries.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory FusionChannels
set_option backward.isDefEq.respectTransparency false
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}

namespace Recoupling
variable (A : N.Recoupling k)

omit [DecidableEq M] in
private theorem restrict_sum {V : Type*} [AddCommMonoid V] (p : M → Bool) (f : M → V)
    (h : ∀ i, ¬p i → f i = 0) : ∑ i, f i = ∑ i : {i // p i}, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => p i = true) f]
  rw [Finset.sum_eq_zero (fun (i : {i // ¬p i}) _ => h i i.property),add_zero]

theorem forward_slots (X Y Z : GradedVec k I) (a b c d e : I) (i j : M)
    (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c) :
    component (assocHom A X Y Z) d (N.pure _ Z e c d j (N.pure X Y a b e i x y) z) =
      ∑ f : I, ∑ u : N.Slot b c f, ∑ v : N.Slot a f d,
        A.F a b c d (e,i,j) (f,u,v) • N.pure X _ a f d v x (N.pure Y Z b c f u y z) := by
  rw [assocHom_pure]
  simp only [Path,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [restrict_sum (N.allows b c f) _ (by intro u hu; simp [pure,hu])]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact restrict_sum (N.allows a f d) _ (by intro v hv; simp [pure,hv])

theorem reverse_slots (X Y Z : GradedVec k I) (a b c d f : I) (u v : M)
    (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c) :
    component (assocInv A X Y Z) d (N.pure X _ a f d v x (N.pure Y Z b c f u y z)) =
      ∑ e : I, ∑ i : N.Slot a b e, ∑ j : N.Slot e c d,
        A.G a b c d (e,i,j) (f,u,v) • N.pure _ Z e c d j (N.pure X Y a b e i x y) z := by
  rw [assocInv_pure]
  simp only [Path,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [restrict_sum (N.allows a b e) _ (by intro i hi; simp [pure,hi])]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact restrict_sum (N.allows e c d) _ (by intro j hj; simp [pure,hj])

end Recoupling
namespace CrossingMatrix
section Sums
variable {J : Type*} {K : Type*} {V : Type*} [AddCommGroup V] [Module k V]
    [Fintype J] [Fintype K] {U W : J → Type*} [∀ j, Fintype (U j)] [∀ j, Fintype (W j)]
    (t : ∀ j, U j → W j → V)

/-- Sum a family of vectors in the same tree basis. -/
theorem collect (c : ∀ _ : K, ∀ j, U j → W j → k) :
    (∑ i, ∑ j, ∑ u, ∑ w, c i j u w • t j u w) =
      ∑ j, ∑ u, ∑ w, (∑ i, c i j u w) • t j u w := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

/-- Collect the coefficients after applying a crossing to the inner vertex. -/
theorem inner_collect {D : J → Type*} [∀ j, Fintype (D j)]
    (c : ∀ j, D j → W j → U j → k) :
    (∑ j, ∑ q, ∑ w, ∑ u, c j q w u • t j u w) =
      ∑ j, ∑ u, ∑ w, (∑ q, c j q w u) • t j u w := by
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

end Sums
end CrossingMatrix

end CatLib.FusionMultiplicity.Rules
