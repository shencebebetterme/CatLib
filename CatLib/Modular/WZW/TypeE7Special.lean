/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:47:12 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Regular
public import CatLib.Modular.WZW.TypeE7Neighbors
public import CatLib.Modular.WZW.TypeE7Residual
public import CatLib.Modular.WZW.TypeE7Fork

/-! # The two exceptional families of E₇ products -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk
local notation "L" => Weight E₇ k
local notation "W" => Weight E₇ (k+1)
local notation "N" => 2 * E₇.shiftedLevel k

private theorem three (a : L) (r : ℕ) (ha : a.val = ![r,0,0,0,0,0,1])
    (f : W → ℂ) (ho : (1 : W → ℂ) ∈ tests f) (hr : ratio a ∈ tests f)
    (hi : (fun x => (ratio a x)⁻¹) ∈ tests f)
    (hs : ∀ x, f x ≠ 0 → ∃ i, (i = 0 ∨ i = 1 ∨ i = 11) ∧ x.degree = a.degree + eps i)
    (x : W) : f x = 0 := by
  have h : 24 < (N) := by
    rw [shiftedLevel,show E₇.dualCoxeter = 18 by decide]
    omega
  have h₁ := (v_primitive k).pow_ne_one_of_pos_of_lt (l := 4) (by decide) (by omega)
  have h₂ := (v_primitive k).pow_ne_one_of_pos_of_lt (l := 24) (by decide) h
  have h₃ : v k ^ 4 ≠ v k ^ 24 :=
    fun e => (show (4 : ℕ) ≠ 24 by decide) ((v_primitive k).pow_inj (by omega) h e)
  have one : gap a 1 = 4 := by norm_num [ha,gap,position,twicePair,simpleCoeff]
  have eleven : gap a 11 = 24 := by norm_num [ha,gap,position,twicePair,simpleCoeff]; ring
  have zero : gap a 0 = 0 := sub_self _
  refine tests_three f ho hr hi h₁ h₂ h₃ ?_ ?_ x
  · intro z hz
    obtain ⟨i,hj,he⟩ := hs z hz
    rw [ratio_up a z i he (gap_nonneg a i)]
    refine ⟨pow_ne_zero _ (v_ne_zero _),?_⟩
    rcases hj with rfl|rfl|rfl <;> simp [zero,one,eleven]
  intro z w hz hw e
  obtain ⟨i,hti,ei⟩ := hs z hz
  obtain ⟨j,htj,ej⟩ := hs w hw
  rw [ratio_up a z i ei (gap_nonneg a i),ratio_up a w j ej (gap_nonneg a j)] at e
  have hb (m : Fin 28) (hm : m = 0 ∨ m = 1 ∨ m = 11) : (gap a m).toNat < (N) := by
    rcases hm with rfl|rfl|rfl <;> omega
  have he := (v_primitive k).pow_inj (hb i hti) (hb j htj) e
  have hij : i = j := by rcases hti with rfl|rfl|rfl <;> rcases htj with rfl|rfl|rfl <;> omega
  subst j
  exact Weight.degree_injective (ei.trans ej.symm)

private theorem reverse_companion (a : L) {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W) (hx : probeDifference hk a (V) f x ≠ 0)
    (i : Fin 28) (he : x.degree = a.degree + eps i)
    (c : L) (sc : Solved hk c) (hc : c.degree = a.degree + eps i) : False := by
  have h : x = closedLabel c := Weight.degree_injective (he.trans hc.symm)
  rw [h] at hx
  exact hx (reverse_zero hk a f e c sc (true,i) hc)

theorem solved_critical (a : L) (b : Before hk a) (r : ℕ) (ha : a.val = ![r,0,0,0,0,0,1]) :
    Solved hk a := by
  intro m f e w
  obtain ⟨ho,hr,hi,hp⟩ := row_tests hk a f e
  have pos (x : W) (hx : probeDifference hk a (V) f x ≠ 0) :
      ∃ i, (i = 0 ∨ i = 1 ∨ i = 11 ∨ i = 12 ∨ i = 19) ∧ x.degree = a.degree + eps i := by
    obtain ⟨i,he⟩ := b.positive hk f e x hx
    have mask : ∀ i : Fin 28, 0 ≤ eps i 1 → 0 ≤ eps i 2 → 0 ≤ eps i 3 → 0 ≤ eps i 4 → 0 ≤ eps i 5 →
        i = 0 ∨ i = 1 ∨ i = 11 ∨ i = 12 ∨ i = 19 := by decide +kernel
    have u (j : Fin 7) (hj : a.val j = 0) := up_coordinate a x i he j hj
    have ht : i = 0 ∨ i = 1 ∨ i = 11 ∨ i = 12 ∨ i = 19 := mask i
      (u 1 (by simp [ha])) (u 2 (by simp [ha])) (u 3 (by simp [ha])) (u 4 (by simp [ha])) (u 5 (by simp [ha]))
    exact ⟨i,ht,he⟩
  rcases r with _|p
  · refine three a 0 ha _ ho hr hi ?_ w
    intro x hx
    obtain ⟨i,ht,he⟩ := pos x hx
    have h := up_coordinate a x i he 0 (by simp [ha])
    refine ⟨i,?_,he⟩
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> simp [eps] at h ⊢
  have lev := a.property
  rw [level_eq,ha] at lev
  norm_num at lev
  let c : L := ⟨![p,0,1,0,0,0,0],by norm_num [level_eq]; omega⟩
  have hc : c.val = ![p,0,1,0,0,0,0] := rfl
  have lc : E₇.level c.val = E₇.level a.val := by norm_num [level_eq,ha,hc]; omega
  have sc := first_neighbor hk p c hc (lc.symm ▸ b.lower)
  have small (x : W) (hx : probeDifference hk a (V) f x ≠ 0) :
      ∃ i, (i = 0 ∨ i = 1 ∨ i = 11 ∨ i = 12) ∧ x.degree = a.degree + eps i := by
    obtain ⟨i,ht,he⟩ := pos x hx
    by_cases h : i = 19
    · subst i
      exfalso
      refine reverse_companion hk a f e x hx 19 he c sc ?_
      ext j
      change Fin 7 at j
      fin_cases j <;> norm_num [Weight.degree,ha,hc,eps]
    exact ⟨i,by omega,he⟩
  rcases le_or_gt k 30 with low|high
  · exact residual_zero a (by omega) low (p+1) (by omega) ha _ _ (ratio_step a)
      small ho hr hi hp w
  let d : L := ⟨![p,1,0,0,0,0,1],by norm_num [level_eq]; omega⟩
  have hd : d.val = ![p,1,0,0,0,0,1] := rfl
  have ld : E₇.level d.val = E₇.level a.val := by norm_num [level_eq,ha,hd]; omega
  have sd := second_neighbor hk p d hd (ld.symm ▸ b.lower) high c hc sc
  refine three a (p+1) ha _ ho hr hi ?_ w
  intro x hx
  obtain ⟨i,ht,he⟩ := small x hx
  by_cases h : i = 12
  · subst i
    exfalso
    refine reverse_companion hk a f e x hx 12 he d sd ?_
    ext j
    change Fin 7 at j
    fin_cases j <;> norm_num [Weight.degree,ha,hd,eps]
  exact ⟨i,by omega,he⟩

theorem solved_fork (a : L) (b : Before hk a) (ha : a.val = ![1,1,0,0,0,0,0]) :
    Solved hk a := by
  have lev := a.property
  rw [level_eq,ha] at lev
  norm_num at lev
  let c : L := ⟨![2,0,0,0,0,0,0],by simpa [level_eq] using lev⟩
  let d : L := ⟨![1,0,0,0,0,1,0],by simpa [level_eq] using lev⟩
  have hc : c.val = ![2,0,0,0,0,0,0] := rfl
  have hd : d.val = ![1,0,0,0,0,1,0] := rfl
  have ld : E₇.level d.val = E₇.level a.val := by norm_num [level_eq,ha,hd]
  have sc := (b.prior c (by norm_num [level_eq,ha,hc]) (by norm_num [size,ha,hc])).2
  have sd := fork_neighbor hk d hd (ld.symm ▸ b.lower) c hc sc
  intro m f e w
  obtain ⟨ho,hr,hi,hp⟩ := row_tests hk a f e
  refine fork_zero a ha _ _ (ratio_step a) ?_ ho hr hi hp w
  intro x hx
  obtain ⟨i,he⟩ := b.positive hk f e x hx
  have mask : ∀ i : Fin 28, 0 ≤ eps i 2 → 0 ≤ eps i 3 → 0 ≤ eps i 4 → 0 ≤ eps i 5 → 0 ≤ eps i 6 →
      i = 0 ∨ i = 6 ∨ i = 12 ∨ i = 13 ∨ i = 24 := by decide +kernel
  have u (j : Fin 7) (hj : a.val j = 0) := up_coordinate a x i he j hj
  have ht : i = 0 ∨ i = 6 ∨ i = 12 ∨ i = 13 ∨ i = 24 := mask i
    (u 2 (by simp [ha])) (u 3 (by simp [ha])) (u 4 (by simp [ha])) (u 5 (by simp [ha])) (u 6 (by simp [ha]))
  by_cases h : i = 24
  · subst i
    exfalso
    refine reverse_companion hk a f e x hx 24 he d sd ?_
    ext j
    change Fin 7 at j
    fin_cases j <;> norm_num [Weight.degree,ha,hd,eps]
  exact ⟨i,by omega,he⟩

end CatLib.WZW.TypeE7
