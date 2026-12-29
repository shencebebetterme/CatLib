/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:05:25 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.VertexScale
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Permuting fusion multiplicity bases

A permutation of the occupied slots, trivial on vertices with a unit
input, gives a normalized vertex gauge. Its action on a recoupling matrix
amounts to independently permuting the four trivalent slots.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open Matrix
open scoped Kronecker
set_option maxHeartbeats 520000

variable {I M k : Type} [DecidableEq I] [Fintype M] [DecidableEq M] [CommRing k]
    {N : Rules I M}

structure SlotPermutation (N : Rules I M) where
  perm : I → I → I → Equiv.Perm M
  unit (a b c : I) : a = N.unit ∨ b = N.unit → perm a b c = 1
  inactive (a b c : I) (i : M) : ¬ N.allows a b c i → perm a b c i = i

namespace SlotPermutation
variable (p : N.SlotPermutation)

omit [Fintype M] in
theorem allows (a b c : I) (i : M) :
    N.allows a b c i ↔ N.allows a b c (p.perm a b c i) := by
  by_cases h : N.allows a b c i
  · refine ⟨fun _ => ?_,fun _ => h⟩
    by_contra hn
    have e := (p.perm a b c).injective (p.inactive a b c _ hn)
    exact hn (e.symm ▸ h)
  · rw [p.inactive a b c i h]

variable (k)
def gauge : N.VertexGauge k := fun t =>
  let σ : Equiv.Perm (N.VertexSlots t) :=
    (p.perm t.1.1 t.1.2.1 t.1.2.2).subtypeEquiv (p.allows _ _ _)
  ⟨σ.permMatrix k,σ⁻¹.permMatrix k,by rw [← permMatrix_mul,inv_mul_cancel,permMatrix_one],
    by rw [← permMatrix_mul,mul_inv_cancel,permMatrix_one]⟩

theorem vertex (a b c : I) :
    (N.vertexAction k a b c (p.gauge k)).val = (p.perm a b c).permMatrix k := by
  by_cases h : a ≠ N.unit ∧ b ≠ N.unit
  · rw [vertexAction,dite_eq_left h]
    let σ : Equiv.Perm {i : M // N.allows a b c i} := (p.perm a b c).subtypeEquiv (p.allows _ _ _)
    change Slots.extend (fun i => N.allows a b c i) (σ.permMatrix k) = _
    ext i j
    by_cases hi : N.allows a b c i
    · by_cases hj : N.allows a b c j
      · simp [Slots.extend,hi,hj,Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,Subtype.ext_iff,σ]
      · have n : p.perm a b c i ≠ j := fun e => hj (e ▸ (p.allows _ _ _ _).mp hi)
        simp [Slots.extend,hi,hj,Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,n]
    · simp [Slots.extend,hi,Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,p.inactive _ _ _ _ hi]
  · rw [vertexAction,dite_eq_right h,p.unit a b c (by tauto),permMatrix_one]
    rfl

omit [Fintype M] in
private theorem pair (f g : Equiv.Perm M) :
    f.permMatrix k ⊗ₖ g.permMatrix k = (f.prodCongr g).toPEquiv.toMatrix := by
  ext ⟨i,j⟩ ⟨x,y⟩
  rw [kronecker_apply]
  by_cases h : f i = x <;> simp [Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,h]

variable {k} [Fintype I]

theorem entry (A : N.Recoupling k) (a b c d x y : I) (i j l m : M) :
    (p.gauge k • A).F a b c d (x,i,j) (y,l,m) =
      A.F a b c d (x,p.perm a b x i,p.perm x c d j)
        (y,p.perm b c y l,p.perm a y d m) := by
  have h := A.vertex_intertwines (p.gauge k) a b c d x y
  simp only [p.vertex k,pair k,PEquiv.mul_toMatrix_toPEquiv,PEquiv.toMatrix_toPEquiv_mul] at h
  have e := congrFun (congrFun h (i,j)) ((p.perm b c y).prodCongr (p.perm a y d) (l,m))
  rw [submatrix_apply,submatrix_apply,Equiv.symm_apply_apply] at e
  exact e

end SlotPermutation
end CatLib.FusionMultiplicity.Rules
