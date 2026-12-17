/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:25:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTensor

/-! # Empty, single and paired tensor factors

Group factors by Hom space for invariant theory, keeping an
equivalence with the original order of the operations. In particular
the two factors in a pair may have the same color.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open PlacePermutation Reynolds
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {I : Type} {s : Finset I} {k : Type} [Field k] (d : I → ℕ)


structure TensorAxes (k : Type) [Field k] (s : Finset I) (R : Type) where
  count : s → ℕ
  index : Words (d ∘ Subtype.val) count ≃ R
  act : GroupTuple d k → R → R → k
  entry : ∀ g i j, tensorPower count (d := d ∘ Subtype.val)
    (fun c => (g c.val).val) i j = act g (index i) (index j)

namespace TensorAxes

def empty (s : Finset I) : TensorAxes d k s Unit where
  count _ := 0
  index := {
    toFun _ := ()
    invFun _ _ := Fin.elim0
    left_inv b := by funext i j; exact Fin.elim0 j
    right_inv _ := rfl }
  act _ _ _ := 1
  entry _ _ _ := by simp [tensorPower]

def once (a : s) (i : s) := if i = a then 1 else 0

def first (a : s) : Fin (once a a) := ⟨0,by simp [once]⟩

def singleIndex (a : s) : Words (d ∘ Subtype.val) (once a) ≃ Fin (d a.val) where
  toFun b := b a (first a)
  invFun x i j := by
    by_cases h : i = a
    · subst i; exact x
    · have := j.isLt
      simp [once,h] at this
  left_inv b := by
    funext i j
    by_cases h : i = a
    · subst i
      have hj : j = first a := Fin.ext (by
        have hu := j.isLt
        simp only [once,ite_true] at hu
        change j.val = 0
        omega)
      subst j
      simp
    · have := j.isLt
      simp [once,h] at this
  right_inv x := by simp

def single (a : s) : TensorAxes d k s (Fin (d a.val)) where
  count := once a
  index := singleIndex d a
  act g := (g a.val).val
  entry g i j := by
    rw [tensorPower,Matrix.of_apply,Finset.prod_eq_single a]
    · rw [Finset.prod_eq_single (first a)]
      · rfl
      · intro t _ ht
        exfalso
        apply ht
        apply Fin.ext
        have hu := t.isLt
        simp only [once,ite_true] at hu
        change t.val = 0
        omega
      · simp
    · intro t _ ht
      have hz : IsEmpty (Fin (once a t)) := by simp [once,ht]
      exact Fintype.prod_empty _
    · simp

variable {d} {R S : Type}

def both (x : TensorAxes d k s R) (y : TensorAxes d k s S) : TensorAxes d k s (R × S) where
  count i := x.count i + y.count i
  index := {
    toFun b := (x.index fun i j => b i (Fin.castAdd (y.count i) j),
      y.index fun i j => b i (Fin.natAdd (x.count i) j))
    invFun t i := Fin.append (x.index.symm t.1 i) (y.index.symm t.2 i)
    left_inv b := by
      funext i
      simp [Fin.append_castAdd_natAdd]
    right_inv t := by
      simp }
  act g i j := x.act g i.1 j.1 * y.act g i.2 j.2
  entry g i j := by
    change _ = x.act g (x.index fun c a => i c (Fin.castAdd (y.count c) a))
        (x.index fun c a => j c (Fin.castAdd (y.count c) a)) *
      y.act g (y.index fun c a => i c (Fin.natAdd (x.count c) a))
        (y.index fun c a => j c (Fin.natAdd (x.count c) a))
    rw [← x.entry,← y.entry]
    simp only [tensorPower,Matrix.of_apply,Fin.prod_univ_add,Finset.prod_mul_distrib]

end TensorAxes
end CatLib.Frobenius
