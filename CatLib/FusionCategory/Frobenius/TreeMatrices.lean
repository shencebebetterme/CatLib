/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:54:54 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorBlocks

/-! # Full path matrices of a recoupling

Keep the zero rows and columns of the disallowed paths. This lets us
compare gauges over different fields without transporting indexing types.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open FusionMultiplicity FusionMultiplicity.Rules Matrix

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {R : Type} [CommRing R]

abbrev Mat (I M R : Type) := Matrix (Path I M) (Path I M) R

section Blocks
variable {J : Type} [Fintype J] [DecidableEq J]

def blocks (P : I → Matrix J J R) : Matrix (I × J) (I × J) R :=
  .of fun i j => if i.1 = j.1 then P i.1 i.2 j.2 else 0

omit [DecidableEq J] in
theorem blocks_mul (P : I → Matrix J J R) (X : Matrix (I × J) (I × J) R)
    (i j : I × J) :
    (blocks P * X) i j = ∑ s, P i.1 i.2 s * X (i.1,s) j := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,blocks,ite_mul]

omit [DecidableEq J] in
theorem mul_blocks (P : I → Matrix J J R) (X : Matrix (I × J) (I × J) R)
    (i j : I × J) :
    (X * blocks P) i j = ∑ s, X i (j.1,s) * P j.1 s j.2 := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,blocks,mul_ite]

omit [DecidableEq J] in
theorem blocks_eq (P Q : I → Matrix J J R) :
    blocks (fun i => P i * Q i) = blocks P * blocks Q := by
  ext i j
  rw [blocks_mul]
  by_cases e : i.1 = j.1 <;> simp [blocks,e,Matrix.mul_apply]

omit [Fintype I] [Fintype J] in
theorem blocks_one : blocks (fun _ : I => (1 : Matrix J J R)) = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [blocks,Matrix.one_apply,ite_and]

def groupBlocks {H : Type} [Group H] (P : I → H →* (Matrix J J R)ˣ) :
    H →* (Matrix (I × J) (I × J) R)ˣ where
  toFun u :=
    ⟨blocks (fun i => (P i u).val),blocks (fun i => (P i u).inv),
      by rw [← blocks_eq]; simp only [Units.val_inv,blocks_one],
      by rw [← blocks_eq]; simp only [Units.inv_val,blocks_one]⟩
  map_one' := by
    apply Units.ext
    change blocks (fun i => (P i 1).val) = 1
    simp only [map_one,Units.val_one,blocks_one]
  map_mul' u v := by
    apply Units.ext
    change blocks (fun i => (P i (u*v)).val) = blocks (fun i => (P i u).val) * blocks (fun i => (P i v).val)
    simp only [map_mul,Units.val_mul,blocks_eq]

theorem diagonal_blocks (P : I → Matrix J J R) (x : I → R) :
    Commute (blocks P) (diagonal (fun i : I × J => x i.1)) := by
  apply Matrix.ext
  intro i j
  rw [mul_diagonal,diagonal_mul]
  by_cases h : i.1 = j.1 <;> simp [blocks,h,mul_comm]

end Blocks

variable (A : N.Recoupling R) (a b c d : I)

def forward : Mat I M R := Matrix.of (A.F a b c d)
def reverse : Mat I M R := Matrix.of (fun q p => A.G a b c d p q)

variable (N R) in
def left := groupBlocks (N.leftGauge R a b c d)

variable (N R) in
def right := groupBlocks (N.rightGauge R a b c d)

theorem forward_gauge (u : N.VertexGauge R) :
    forward (u • A) a b c d =
      (left N R a b c d u).val * forward A a b c d * (right N R a b c d u).inv := by
  ext p q
  change (u • A).forward a b c d p.1 q.1 p.2 q.2 =
    (blocks (fun z => (N.leftGauge R a b c d z u).val) * forward A a b c d *
     blocks (fun z => (N.rightGauge R a b c d z u).inv)) p q
  rw [Recoupling.smul_forward,gaugeForward,Slots.changeBasis,mul_blocks,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun s _ => by rw [blocks_mul,Matrix.mul_apply]; rfl

theorem reverse_gauge (u : N.VertexGauge R) :
    reverse (u • A) a b c d =
      (right N R a b c d u).val * reverse A a b c d * (left N R a b c d u).inv := by
  ext q p
  change (u • A).backward a b c d p.1 q.1 q.2 p.2 =
    (blocks (fun z => (N.rightGauge R a b c d z u).val) * reverse A a b c d *
     blocks (fun z => (N.leftGauge R a b c d z u).inv)) q p
  rw [Recoupling.smul_backward,gaugeBackward,Slots.changeBasis,mul_blocks,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun s _ => by rw [blocks_mul,Matrix.mul_apply]; rfl

end CatLib.Frobenius.Growth
