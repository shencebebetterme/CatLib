/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:59:03 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8PathTensor
public import CatLib.Modular.WZW.TypeE8Parents

/-! # Occurrence of the first E₈ adjoint shifts

The preferred positive shifts of level one or two admit direct
highest tensors, including the three branches above vertex five.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType QuantumGroup QuantumGroup.Lusztig CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {k l : ℕ}

private theorem path_0 (μ : Fin 8 → ℤ) :
    Early.Path μ 0 :=
  .top (by decide)

private theorem path_1 (μ : Fin 8 → ℤ) (h7 : μ 7 = 0) :
    Early.Path μ 1 :=
  .up 7 h7 (by decide) (by decide) (by decide) (by decide)
    (path_0 μ)

private theorem path_2 (μ : Fin 8 → ℤ) (h6 : μ 6 = 0) (h7 : μ 7 = 0) :
    Early.Path μ 2 :=
  .up 6 h6 (by decide) (by decide) (by decide) (by decide)
    (path_1 μ h7)

private theorem path_3 (μ : Fin 8 → ℤ) (h5 : μ 5 = 0) (h6 : μ 6 = 0) (h7 : μ 7 = 0) :
    Early.Path μ 3 :=
  .up 5 h5 (by decide) (by decide) (by decide) (by decide)
    (path_2 μ h6 h7)

private theorem path_4 (μ : Fin 8 → ℤ) (h4 : μ 4 = 0) (h5 : μ 5 = 0) (h6 : μ 6 = 0) (h7 : μ 7 = 0) :
    Early.Path μ 4 :=
  .up 4 h4 (by decide) (by decide) (by decide) (by decide)
    (path_3 μ h5 h6 h7)

private theorem path_5 (μ : Fin 8 → ℤ) (h3 : μ 3 = 0) (h4 : μ 4 = 0) (h5 : μ 5 = 0) (h6 : μ 6 = 0) (h7 : μ 7 = 0) :
    Early.Path μ 5 :=
  .up 3 h3 (by decide) (by decide) (by decide) (by decide)
    (path_4 μ h4 h5 h6 h7)

private theorem path_6 (μ : Fin 8 → ℤ) (h1 : μ 1 = 0) (h3 : μ 3 = 0) (h4 : μ 4 = 0) (h5 : μ 5 = 0) (h6 : μ 6 = 0) (h7 : μ 7 = 0) :
    Early.Path μ 6 :=
  .up 1 h1 (by decide) (by decide) (by decide) (by decide)
    (path_5 μ h3 h4 h5 h6 h7)

private theorem path_7 (μ : Fin 8 → ℤ) (h2 : μ 2 = 0) (h3 : μ 3 = 0) (h4 : μ 4 = 0) (h5 : μ 5 = 0) (h6 : μ 6 = 0) (h7 : μ 7 = 0) :
    Early.Path μ 7 :=
  .up 2 h2 (by decide) (by decide) (by decide) (by decide)
    (path_5 μ h3 h4 h5 h6 h7)

private theorem path_9 (μ : Fin 8 → ℤ) (h0 : μ 0 = 0) (h2 : μ 2 = 0) (h3 : μ 3 = 0) (h4 : μ 4 = 0) (h5 : μ 5 = 0) (h6 : μ 6 = 0) (h7 : μ 7 = 0) :
    Early.Path μ 8 :=
  .up 0 h0 (by decide) (by decide) (by decide) (by decide)
    (path_7 μ h2 h3 h4 h5 h6 h7)

theorem early_occurs (hk : 2 ≤ k) (a : Weight .E₈ k) (x : Weight .E₈ l) (i : Fin 120)
    (he : x.degree = a.degree + eps i) (hi : i ∈ newIndices a) (hle : i.val ≤ 7 ∨ i = 9) :
    ∃ w, GradedHighest x.val (a.integrableModule ⊗ (adjoint hk).integrableModule).obj w := by
  rw [mem_newIndices] at hi
  rcases hi with rfl |
    ⟨rfl,h7⟩ |
    ⟨rfl,h7,h6⟩ |
    ⟨rfl,h7,h6,h5⟩ |
    ⟨rfl,h7,h6,h5,h4⟩ |
    ⟨rfl,h7,h6,h5,h4,h3⟩ |
    ⟨rfl,h7,h6,h5,h4,h3,h1⟩ |
    ⟨rfl,h7,h6,h5,h4,h3,h2⟩ |
    ⟨rfl,h7,h6,h5,h4,h3,h2,h0⟩ | ⟨rfl,_⟩
  · refine Early.Partial.highest hk a x 0 he ?_
    rw [he]
    refine path_0 _
  · refine Early.Partial.highest hk a x 1 he ?_
    rw [he]
    refine path_1 _ ?_
    all_goals simp [Pi.add_apply,Weight.degree,eps_1,h7]
  · refine Early.Partial.highest hk a x 2 he ?_
    rw [he]
    refine path_2 _ ?_ ?_
    all_goals simp [Pi.add_apply,Weight.degree,eps_2,h6,h7]
  · refine Early.Partial.highest hk a x 3 he ?_
    rw [he]
    refine path_3 _ ?_ ?_ ?_
    all_goals simp [Pi.add_apply,Weight.degree,eps_3,h5,h6,h7]
  · refine Early.Partial.highest hk a x 4 he ?_
    rw [he]
    refine path_4 _ ?_ ?_ ?_ ?_
    all_goals simp [Pi.add_apply,Weight.degree,eps_4,h4,h5,h6,h7]
  · refine Early.Partial.highest hk a x 5 he ?_
    rw [he]
    refine path_5 _ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Pi.add_apply,Weight.degree,eps_5,h3,h4,h5,h6,h7]
  · refine Early.Partial.highest hk a x 6 he ?_
    rw [he]
    refine path_6 _ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Pi.add_apply,Weight.degree,eps_6,h1,h3,h4,h5,h6,h7]
  · refine Early.Partial.highest hk a x 7 he ?_
    rw [he]
    refine path_7 _ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Pi.add_apply,Weight.degree,eps_7,h2,h3,h4,h5,h6,h7]
  · refine Early.Partial.highest hk a x 8 he ?_
    rw [he]
    refine path_9 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Pi.add_apply,Weight.degree,eps_9,h0,h2,h3,h4,h5,h6,h7]
  · omega

end CatLib.WZW.TypeE8
