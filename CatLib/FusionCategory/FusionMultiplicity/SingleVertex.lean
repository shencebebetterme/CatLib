/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:11:15 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.VertexScale

/-! # A basis change at a single fully occupied vertex -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false

variable {I M k : Type} [DecidableEq I] [Fintype M] [DecidableEq M]
    [CommRing k] (N : Rules I M) (p : N.GaugeVertex)
    (full : ∀ i, N.allows p.1.1 p.1.2.1 p.1.2.2 i) (U : (Matrix M M k)ˣ)

def fullVertexSlots : M ≃ N.VertexSlots p where
  toFun i := ⟨i,full i⟩
  invFun i := i.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- The full general linear group acting at one chosen vertex. -/
def singleVertexGauge : N.VertexGauge k :=
  Pi.mulSingle p (Units.map (Matrix.reindexRingEquiv k (N.fullVertexSlots p full)).toMonoidHom U)

theorem singleVertex_action (a b c : I) :
    (N.vertexAction k a b c (N.singleVertexGauge p full U)).val =
      if (a,b,c) = p.val then U.val else 1 := by
  split
  · rename_i h
    rcases p with ⟨⟨d,e,f⟩,hp⟩
    change (a,b,c) = (d,e,f) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rw [vertexAction,dite_eq_left hp]
    let t : N.GaugeVertex := ⟨(a,b,c),hp⟩
    change Slots.extend (fun i => N.allows a b c i) (N.singleVertexGauge t full U t).val = _
    rw [singleVertexGauge,Pi.mulSingle_eq_same]
    ext i j
    simp only [Slots.extend,Matrix.of_apply,dite_eq_left (show N.allows a b c i from full i),
      dite_eq_left (show N.allows a b c j from full j)]
    rfl
  · rename_i h
    rw [vertexAction]
    split
    · rename_i v
      let t : N.GaugeVertex := ⟨(a,b,c),v⟩
      have ne : t ≠ p := fun z => h (congrArg Subtype.val z)
      change Slots.extend _ (N.singleVertexGauge p full U t).val = _
      rw [singleVertexGauge,Pi.mulSingle_eq_of_ne ne]
      exact Slots.extend_one _
    · rfl

variable {N} [Fintype I] (R : N.Recoupling k)

theorem Recoupling.singleVertex_fixed (a b c d x y : I)
    (l : (a,b,x) ≠ p.val) (m : (x,c,d) ≠ p.val)
    (r : (b,c,y) ≠ p.val) (t : (a,y,d) ≠ p.val) :
    (N.singleVertexGauge p full U • R).forward a b c d x y = R.forward a b c d x y := by
  have e := R.vertex_intertwines (N.singleVertexGauge p full U) a b c d x y
  simpa only [singleVertex_action,ite_eq_right l,ite_eq_right m,ite_eq_right r,ite_eq_right t,
    one_kronecker_one,Matrix.one_mul,Matrix.mul_one] using e

/-- Fix one of the two vertex slots and vary the other. -/
def oneSlot (b : Bool) (a i : M) : M × M := if b then (i,a) else (a,i)

/-- If the same basis is changed on exactly one vertex of each tree,
any block obtained by fixing the other slots transforms by conjugation. -/
theorem Slots.intertwine {A B : SlotPair M k} (rows cols : Bool)
    (i j : M) (U : Matrix M M k)
    (h : A * (if cols then U ⊗ₖ 1 else 1 ⊗ₖ U) =
      (if rows then U ⊗ₖ 1 else 1 ⊗ₖ U) * B) :
    (Matrix.of fun r c => A (oneSlot rows i r) (oneSlot cols j c)) * U =
      U * (Matrix.of fun r c => B (oneSlot rows i r) (oneSlot cols j c)) := by
  ext r c
  have w := congrFun (congrFun h (oneSlot rows i r)) (oneSlot cols j c)
  cases rows <;> cases cols <;>
    simpa [oneSlot,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply] using w

end CatLib.FusionMultiplicity.Rules
