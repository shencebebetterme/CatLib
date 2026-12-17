/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:01:26 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.RecouplingTangentNormalization
public import CatLib.FusionCategory.Deformation.AssociatorOrbit

/-! # Integrating slot matrices over the dual numbers

An arbitrary square matrix `U` gives an invertible basis change `1 + εU`.
For a normalized two-cochain, extending the active matrices by the identity
recovers exactly the identity and the extracted tangent in each vertex.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory Matrix CatLib.Affine CatLib.DavydovYetter TrivSqZeroExt
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]

namespace Slots
variable {S : Type} [Fintype S] [DecidableEq S]

/-- The linear term `εU` of a change of basis. -/
def infinitesimalMatrix (U : Matrix S S k) : Matrix S S (DualNumber k) :=
  of fun i j => inr (U i j)

omit [DecidableEq S] in
theorem infinitesimalMatrix_sq (U : Matrix S S k) :
    infinitesimalMatrix U * infinitesimalMatrix U = 0 := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, infinitesimalMatrix, Matrix.of_apply, inr_mul_inr,
    Finset.sum_const_zero, Matrix.zero_apply]

/-- The invertible matrix `I + εU`, with inverse `I - εU`. -/
def infinitesimalBasis (U : Matrix S S k) : (Matrix S S (DualNumber k))ˣ where
  val := 1 + infinitesimalMatrix U
  inv := 1 - infinitesimalMatrix U
  val_inv := by rw [add_mul, one_mul, mul_sub, mul_one, infinitesimalMatrix_sq]; abel
  inv_val := by rw [mul_add, mul_one, sub_mul, one_mul, infinitesimalMatrix_sq]; abel

@[simp] theorem fst_basis (U : Matrix S S k) (i j : S) :
    ((infinitesimalBasis U).val i j).fst = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [infinitesimalBasis, infinitesimalMatrix, h]

@[simp] theorem snd_basis (U : Matrix S S k) (i j : S) :
    ((infinitesimalBasis U).val i j).snd = U i j := by
  by_cases h : i = j <;> simp [infinitesimalBasis, infinitesimalMatrix, h]

end Slots

namespace Recoupling
variable {N : Rules I M} (A : N.Recoupling k) (u : TwoCochain (𝟭 A.Space))

/-- The normalized gauge group uses only non-unit vertices and admissible slots. -/
def tangentGauge : N.VertexGauge (DualNumber k) :=
  fun t => Slots.infinitesimalBasis (of fun i j => A.vertexEntry u t.val.1 t.val.2.1 t.val.2.2 i j)

theorem tangentGauge_reduces :
    mapGauge (residueDual k).toRingHom (A.tangentGauge u) = 1 := by
  funext t
  apply Units.ext
  ext i j
  change (((A.tangentGauge u t).val i j).fst) = (1 : Matrix _ _ k) i j
  rw [tangentGauge, Slots.fst_basis, Matrix.one_apply]

theorem fst_vertex (a b c : I) (i j : M) :
    ((N.vertexAction (DualNumber k) a b c (A.tangentGauge u)).val i j).fst =
      if i = j then 1 else 0 := by
  have he := map_vertex (residueDual k).toRingHom (A.tangentGauge u) a b c
  rw [A.tangentGauge_reduces, map_one] at he
  exact (congrArg (fun g => (Units.val g : Matrix M M k) i j) he).trans Matrix.one_apply

theorem snd_vertex (hu : A.Normalized u) (a b c : I) (i j : M) :
    ((N.vertexAction (DualNumber k) a b c (A.tangentGauge u)).val i j).snd =
      A.vertexEntry u a b c i j := by
  by_cases h : a ≠ N.unit ∧ b ≠ N.unit
  · let t : N.GaugeVertex := ⟨(a,b,c),h⟩
    unfold vertexAction
    rw [dite_eq_left h]
    change (Slots.extend (fun s => N.allows a b c s) (A.tangentGauge u t).val i j).snd = _
    by_cases hi : N.allows a b c i
    · by_cases hj : N.allows a b c j
      · simp [Slots.extend, hi, hj, tangentGauge, t]
      · simp [Slots.extend, hi, hj, A.vertexEntry_invalid_col u i hj]
    · rw [A.vertexEntry_invalid_row u j hi]
      simp only [Slots.extend, Matrix.of_apply, dite_eq_right hi]
      split <;> rfl
  · have hz : a = N.unit ∨ b = N.unit := by tauto
    rw [hu a b c i j hz]
    unfold vertexAction
    rw [dite_eq_right h]
    change ((1 : Matrix M M (DualNumber k)) i j).snd = 0
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The two left vertices contribute additively to the first-order transformation. -/
theorem snd_left_mul (hu : A.Normalized u) (a b c d x y : I) (i j l m : M) :
    (((N.leftGauge (DualNumber k) a b c d x (A.tangentGauge u)).val *
      (A.map (algebraMap k (DualNumber k))).forward a b c d x y) (i,j) (l,m)).snd =
    (∑ r, A.vertexEntry u a b x i r * A.F a b c d (x,r,j) (y,l,m)) +
    (∑ r, A.vertexEntry u x c d j r * A.F a b c d (x,i,r) (y,l,m)) := by
  have ev (p : M × M) :
      (A.map (algebraMap k (DualNumber k))).forward a b c d x y p (l,m) =
        inl (A.F a b c d (x,p) (y,l,m)) := rfl
  have le (p : M × M) :
      (N.leftGauge (DualNumber k) a b c d x (A.tangentGauge u)).val (i,j) p =
      (N.vertexAction _ a b x (A.tangentGauge u)).val i p.1 *
        (N.vertexAction _ x c d (A.tangentGauge u)).val j p.2 := rfl
  simp only [Matrix.mul_apply, snd_sum, Fintype.sum_prod_type, le, ev, Recoupling.snd_mul,
    fst_inl, snd_inl, mul_zero, add_zero, A.fst_vertex u, A.snd_vertex u hu,
    add_mul, Finset.sum_add_distrib]
  simp [mul_ite, ite_mul, Finset.sum_ite_irrel]

/-- The right path gives the two remaining terms and the derivative of `D`. -/
theorem snd_mul_right (hu : A.Normalized u) (D : N.Recoupling (DualNumber k))
    (hD : D.map (residueDual k).toRingHom = A) (a b c d x y : I) (i j l m : M) :
    ((D.forward a b c d x y *
      (N.rightGauge (DualNumber k) a b c d y (A.tangentGauge u)).val) (i,j) (l,m)).snd =
    (D.F a b c d (x,i,j) (y,l,m)).snd +
      ((∑ r, A.F a b c d (x,i,j) (y,r,m) * A.vertexEntry u b c y r l) +
       (∑ r, A.F a b c d (x,i,j) (y,l,r) * A.vertexEntry u a y d r m)) := by
  have re (p : M × M) :
      (N.rightGauge (DualNumber k) a b c d y (A.tangentGauge u)).val p (l,m) =
      (N.vertexAction _ b c y (A.tangentGauge u)).val p.1 l *
        (N.vertexAction _ a y d (A.tangentGauge u)).val p.2 m := rfl
  simp only [Matrix.mul_apply, snd_sum, Fintype.sum_prod_type, re, forward, Matrix.of_apply,
    Recoupling.snd_mul, fst_mul, A.fst_F D hD, A.fst_vertex u, A.snd_vertex u hu,
    mul_add, Finset.sum_add_distrib]
  simp [mul_ite, ite_mul, Finset.sum_ite_irrel]

end Recoupling
end CatLib.FusionMultiplicity.Rules
