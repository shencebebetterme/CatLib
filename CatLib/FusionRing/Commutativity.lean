/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:23:43 +08:00
-/
module

public import CatLib.FusionRing.Dimension.FusionFPDimension

/-! # Commutativity from a large commuting family of basis elements -/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped Classical
open Finset

variable {I A : Type*} [Ring A] [Fintype I] (B : BasedRingData I A)

/-- A noncentral simple must fail to commute with at least three simples.
Cyclicity kills all but one possible coordinate of the commutator.
Its Frobenius–Perron dimension kills the last one. -/
theorem basis_central_of_two_exceptions (hu : B.IsUnital) (s : Finset I) (small : s.card ≤ 2)
    (i : I) (h : ∀ k ∉ s, B.basis i * B.basis k = B.basis k * B.basis i) (j : I) :
    B.basis i * B.basis j = B.basis j * B.basis i := by
  by_cases hj : j ∈ s
  · have one : (s.erase j).card ≤ 1 := by rw [card_erase_of_mem hj]; omega
    obtain ⟨a,ha⟩ : ∃ a : I, ∀ k ∈ s.erase j, k = a := by
      by_cases e : (s.erase j).Nonempty
      · obtain ⟨a,ma⟩ := e
        exact ⟨a,fun _ mk => card_le_one.mp one _ mk _ ma⟩
      exact ⟨j,fun _ mk => (e ⟨_,mk⟩).elim⟩
    let x := B.basis i * B.basis j - B.basis j * B.basis i
    have van (l : I) (hn : l ≠ B.dual a) : B.basis.repr x l = 0 := by
      let k := B.dual l
      have ne : k ≠ a := fun e => hn ((B.dual_involutive l).symm.trans (congrArg B.dual e))
      have eq : B.coeff i j (B.dual k) = B.coeff j i (B.dual k) := by
        by_cases m : k = j
        · rw [m,B.coeff_cyclic j i j]
        have c := h k (fun mk => ne (ha k (mem_erase.mpr ⟨m,mk⟩)))
        rw [B.coeff_cyclic i j k,B.coeff_cyclic j k i,B.coeff_cyclic j i k]
        change B.basis.repr (B.basis k * B.basis i) _ =
          B.basis.repr (B.basis i * B.basis k) _
        rw [c]
      dsimp only [k] at eq
      rw [B.dual_involutive] at eq
      unfold x
      rw [map_sub,Finsupp.sub_apply,sub_eq_zero]
      exact eq
    have w : x = B.basis.repr x (B.dual a) • B.basis (B.dual a) := by
      exact (B.basis.sum_repr x).symm.trans (sum_eq_single_of_mem _ (mem_univ _)
        (fun l _ hn => by rw [van l hn,zero_smul]))
    let f := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
    have fx : f x = 0 := by simp only [x,map_sub,map_mul,mul_comm,sub_self]
    rw [w,map_zsmul,zsmul_eq_mul] at fx
    have nz : f (B.basis (B.dual a)) ≠ 0 := (B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) _).ne'
    have zero := Int.cast_eq_zero.mp ((mul_eq_zero.mp fx).resolve_right nz)
    exact sub_eq_zero.mp (w.trans (by rw [zero,zero_smul]))
  exact h j hj

/-- Pairwise commutativity off a set of at most two labels suffices. -/
theorem commutative_of_two_exceptions (hu : B.IsUnital) (s : Finset I) (small : s.card ≤ 2)
    (h : ∀ i ∉ s, ∀ j ∉ s, B.basis i * B.basis j = B.basis j * B.basis i) :
    IsMulCommutative A := by
  have e (i : I) : LinearMap.mulLeft ℤ (B.basis i) = LinearMap.mulRight ℤ (B.basis i) :=
    B.basis.ext (B.basis_central_of_two_exceptions hu s small i
      (fun j hj => (B.basis_central_of_two_exceptions hu s small j (h j hj) i).symm))
  refine ⟨⟨fun a b => ?_⟩⟩
  have v : LinearMap.mulLeft ℤ b = LinearMap.mulRight ℤ b :=
    B.basis.ext (fun i => (LinearMap.congr_fun (e i) b).symm)
  exact (LinearMap.congr_fun v a).symm

end CatLib.BasedRingData
