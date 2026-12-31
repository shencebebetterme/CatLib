/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:37:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WeightTransfer

/-! # Filtrations by the absolute values of generalized eigenvalues -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Spectrum
variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E] {S : End ℂ V} {T : End ℂ W} {R : End ℂ E}
    {a b : ℂ} {x : V} {y : W}
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]

def cutoff (t : ℝ) (z : ℂ) : ℂ := if t ≤ ‖z‖ then 1 else 0

/-- Sum of the generalized eigenspaces of modulus at least `t`. -/
def above (S : End ℂ V) (t : ℝ) : Submodule ℂ V :=
  LinearMap.ker (grade (cutoff t) S - 1)

variable {t : ℝ}

theorem mem_above : x ∈ above S t ↔ grade (cutoff t) S x = x :=
  show _ - x = 0 ↔ _ from sub_eq_zero

theorem included (m : x ∈ S.maxGenEigenspace a) (l : t ≤ ‖a‖) : x ∈ above S t := by
  rw [mem_above,grade_apply _ m,cutoff,ite_eq_left l,one_smul]

theorem threshold (m : x ∈ S.maxGenEigenspace a) (n : x ≠ 0) (e : x ∈ above S t) :
    t ≤ ‖a‖ := by
  by_contra l
  rw [mem_above,grade_apply _ m,cutoff,ite_eq_right l,zero_smul] at e
  exact n e.symm

theorem above_cases (T : End ℂ W) (P : W → Prop)
    (h : ∀ b y, y ∈ T.maxGenEigenspace b → t ≤ ‖b‖ → P y)
    (z : P 0) (add : ∀ x y, P x → P y → P (x+y)) (m : y ∈ above T t) : P y := by
  rw [← mem_above.mp m]
  refine cases T (fun w => P (grade (cutoff t) T w)) ?_ (by rwa [map_zero])
    (fun u v a b => by rw [map_add]; exact add _ _ a b) y
  intro b w e
  rw [grade_apply _ e,cutoff]
  split
  · rename_i l
    rw [one_smul]; exact h b w e l
  rw [zero_smul]; exact z

/-- A bilinear intertwiner with no contracting weights in the first
variable preserves the filtration in its second variable. -/
theorem lower_product (B : V →ₗ[ℂ] W →ₗ[ℂ] E)
    (h : ∀ v w, R (B v w) = B (S v) (T w)) (l : LowerBound S)
    (x : V) (m : y ∈ above T t) : B x y ∈ above R t := by
  refine cases S (fun v => B v y ∈ above R t) ?_
    (by simp) (fun u v a b => by rw [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ a b) x
  intro a v e
  by_cases z : v = 0
  · simp [z]
  have c := l _ (root.mp (value e z))
  refine above_cases T (fun w => B v w ∈ above R t) ?_
    (by simp) (fun p q i j => by rw [map_add]; exact Submodule.add_mem _ i j) m
  intro b w f d
  apply included (product B h e f)
  rw [norm_mul]
  exact d.trans (le_mul_of_one_le_left (norm_nonneg _) c)

theorem lower_of_product (B : V →ₗ[ℂ] W →ₗ[ℂ] W)
    (h : ∀ v w, T (B v w) = B (S v) (T w)) (i : Injective B)
    (u : IsUnit T) (l : ∀ v t w, w ∈ above T t → B v w ∈ above T t) :
    LowerBound S := by
  intro a ha
  obtain ⟨v,e,n⟩ := (root.mpr ha).exists_hasEigenvector
  by_contra! m
  apply n
  apply i
  rw [map_zero]
  apply LinearMap.ext
  intro w
  change B v w = 0
  refine cases T (fun z => B v z = 0) ?_ (map_zero _) (fun x y p q => by rw [map_add,p,q,zero_add]) w
  intro b y d
  by_contra k
  have ne : y ≠ 0 := fun g => k (by rw [g,map_zero])
  have bne : b ≠ 0 := by
    intro f
    obtain ⟨x,p,q⟩ := (value d ne).exists_hasEigenvector
    exact q ((End.isUnit_iff _ |>.mp u).1 (by rw [map_zero,End.mem_eigenspace_iff.mp p,f,zero_smul]))
  have a' : v ∈ S.maxGenEigenspace a := End.eigenspace_le_maxGenEigenspace e
  have r := threshold (product B h a' d) k (l v _ y (included d le_rfl))
  rw [norm_mul] at r
  exact (not_lt.mpr r) (mul_lt_of_lt_one_left (norm_pos_iff.mpr bne) m)

end Spectrum

end CatLib.Frobenius.Growth
