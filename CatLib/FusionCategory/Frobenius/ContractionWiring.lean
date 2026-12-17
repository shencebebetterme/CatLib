/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:46:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContractionRouting

/-! # A place permutation is the sum over labels of a directed graph -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open PlacePermutation
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {I V : Type} [Fintype I] [Fintype V] {k : Type} [Field k]
    {m n : I → ℕ} (d : I → ℕ)

def wire (h : m = n) (σ : Perms n) (i : I) : Fin (m i) ≃ Fin (n i) :=
  (finCongr (congrFun h i)).trans (σ i).symm

theorem wire_matrix (h : m = n) (σ : Perms n) (c : Words d m) (b : Words d n) :
    (h.symm ▸ tensorOp k d σ : Matrix (Words d m) (Words d n) k) c b =
      if c = (fun i => b i ∘ wire h σ i) then 1 else 0 := by
  subst m
  change tensorOp k d σ c b = _
  rw [tensorOp,Matrix.of_apply]
  split
  · rename_i hc
    refine Finset.prod_eq_one fun i _ => ?_
    rw [op_apply,ite_eq_left]
    · rw [hc]
      funext j
      simp [wire]
  · rename_i hc
    have hn : ∃ i, c i ∘ σ i ≠ b i := by
      by_contra! he
      apply hc
      funext i j
      rw [← he i]
      simp [wire]
    obtain ⟨i,hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

variable {d} {p q : V → I → ℕ}
    (X : ∀ a, Mixed d (p a) (q a) k)
    (h : total q = total p) (σ : Perms (total p))

def output (p : V → I → ℕ) (a : V) : Finset (Edges (total p)) :=
  incident p (fun _ => Equiv.refl _) a

def input (h : total q = total p) (σ : Perms (total p)) (a : V) : Finset (Edges (total p)) :=
  incident q (wire h σ) a

def factor (a : V) : Table (Values d (total p)) k := fun x y =>
  X a (readSlots d p (fun _ => Equiv.refl _) a x) (readSlots d q (wire h σ) a y)

omit [Field k] in
theorem supported (a : V) : Supported (output p a) (input h σ a) (factor X h σ a) := by
  intro x y z t hx hy
  rw [factor,factor,read_eq p (fun _ => Equiv.refl _) a hx,read_eq q (wire h σ) a hy]

theorem pair_wire :
    pair X (h.symm ▸ tensorOp k d σ) =
      ∑ x : Labels (Values d (total p)), ∏ a, factor X h σ a x x := by
  simp only [pair,LinearMap.coe_mk,AddHom.coe_mk]
  refine Fintype.sum_equiv (assignment d (total p)) _ _ fun b => ?_
  rw [Finset.sum_eq_single (fun i => b i ∘ wire h σ i)]
  · rw [wire_matrix d h,ite_eq_left rfl,mul_one]
    rfl
  · intro c _ hc
    rw [wire_matrix d h,ite_eq_right hc,mul_zero]
  · simp

end CatLib.Frobenius.Contraction
