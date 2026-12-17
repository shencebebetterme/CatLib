/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:30:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TensorPorts
public import CatLib.FusionCategory.Frobenius.ChangeEntries

/-! # Realization of coordinate formulas by mixed tensors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open PlacePermutation Reynolds FusionTree Module
open scoped NNReal Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {I : Type} {s : Finset I} {k : Type} [Field k] {d : I → ℕ}


variable {R S : Type}

/-- Coordinates of an operation after an arbitrary change of bases.
The two equivalences retain the original order of all its factors. -/
structure PackedBlock (a : GroupTuple d k → R → S → k) where
  tensor : LocalTensor d k
  out : tensor.Rows ≃ R
  inp : tensor.Cols ≃ S
  block : ∀ g i j, tensor.block g i j = a g (out i) (inp j)

namespace PackedBlock
variable {a : GroupTuple d k → R → S → k}

theorem integral (p : PackedBlock a) (w : AbsoluteValue k ℝ≥0) (g : GroupTuple d k) :
    p.tensor.Integral w g ↔ ∀ i j, w (a g i j) ≤ 1 := by
  constructor
  · intro h i j
    have h' := h (p.out.symm i) (p.inp.symm j)
    rw [p.block,p.out.apply_symm_apply,p.inp.apply_symm_apply] at h'
    exact h'
  · intro h i j
    rw [p.block]
    exact h _ _

def build [Fintype R] [Fintype S] (x : TensorAxes d k s R) (y : TensorAxes d k s S)
    (f : R → S → k) (h : ∀ g i j, TensorAxes.transform x y f g i j = a g i j) :
    PackedBlock a where
  tensor := x.pack y f
  out := x.index
  inp := y.index
  block g i j := (x.block y f g i j).trans (h _ _ _)

variable {V W Z : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup Z] [Module k Z] (d : I → ℕ) (i j t : I)
    (u : Basis (Fin (d i)) k V) (v : Basis (Fin (d j)) k W)
    (z : Basis (Fin (d t)) k Z)
open TensorAxes

def constant (f : V) :
    PackedBlock (fun g : GroupTuple d k => fun r (_ : Unit) => (change u (g i)).repr f r) := by
  let s : Finset I := {i}
  refine build (single d (s := s) ⟨i,by simp [s]⟩) (empty d s) (fun r _ => u.repr f r) ?_
  intro g r _
  simp [transform,single,empty,change_repr]

def twoOutput (f : V ⊗[k] W) :
    PackedBlock (fun g : GroupTuple d k => fun (r : Fin (d i) × Fin (d j)) (_ : Unit) =>
      ((change u (g i)).tensorProduct (change v (g j))).repr f r) := by
  let s : Finset I := {i,j}
  refine build ((single d (s := s) ⟨i,by simp [s]⟩).both (single d ⟨j,by simp [s]⟩))
    (empty d s) (fun r _ => (u.tensorProduct v).repr f r) ?_
  rintro g ⟨r,l⟩ _
  simp [transform,both,single,empty,change_tensor_repr]

def pairing (L : V →ₗ[k] W →ₗ[k] k) :
    PackedBlock (fun g : GroupTuple d k => fun (_ : Unit) (c : Fin (d i) × Fin (d j)) =>
      L (change u (g i) c.1) (change v (g j) c.2)) := by
  let s : Finset I := {i,j}
  refine build (empty d s) ((single d ⟨i,by simp [s]⟩).both (single d ⟨j,by simp [s]⟩))
    (fun _ c => L (u c.1) (v c.2)) ?_
  intro g _ c
  rw [change_bilinear]
  simp only [transform,empty,both,single,Fintype.sum_unique,one_mul,smul_eq_mul]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

def bilinear (L : V →ₗ[k] W →ₗ[k] Z) :
    PackedBlock (fun g : GroupTuple d k => fun r (c : Fin (d i) × Fin (d j)) =>
      (change z (g t)).repr (L (change u (g i) c.1) (change v (g j) c.2)) r) := by
  let s : Finset I := {i,j,t}
  refine build (single d (s := s) ⟨t,by simp [s]⟩)
    ((single d ⟨i,by simp [s]⟩).both (single d ⟨j,by simp [s]⟩))
    (fun r c => z.repr (L (u c.1) (v c.2)) r) ?_
  intro g r c
  rw [change_bilinear]
  simp only [transform,both,single,map_sum,Finsupp.finsetSum_apply,map_smul,
    Finsupp.smul_apply,smul_eq_mul,change_repr]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end PackedBlock
end CatLib.Frobenius
