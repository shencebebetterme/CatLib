/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.PivotSpectrum
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Profiles

/-! # The rank-eight spectrum in Theorem 4.3 -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction FourPivot Finset
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local instance] centerRigid fusionCategory_center

private def bad : List Column :=
  [⟨1,0,3,4⟩, ⟨0,1,2,1⟩, ⟨0,1,1,2⟩, ⟨0,1,2,0⟩, ⟨0,1,1,0⟩, ⟨0,0,1,2⟩, ⟨0,0,1,0⟩]

private def good : List Column :=
  [⟨1,0,3,4⟩, ⟨0,1,2,3⟩, ⟨0,1,2,0⟩, ⟨0,1,1,0⟩, ⟨0,1,1,0⟩, ⟨0,0,1,0⟩, ⟨0,0,1,0⟩]

set_option maxHeartbeats 4500000 in
private theorem candidates : profiles .eight = [bad, good] := by decide +kernel

private def lab : Fin 8 → Column :=
  ![⟨0,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,1,0⟩, ⟨0,1,1,0⟩,
    ⟨0,1,1,0⟩, ⟨0,1,2,0⟩, ⟨0,1,2,3⟩, ⟨1,0,3,4⟩]

private theorem form (f : Column → ℕ) :
    ∑ i, f (lab i) = (good.map f).sum + f (lab 0) := by
  simp [Fin.sum_univ_succ, lab, good]
  ac_rfl

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (h : HeckeCenter C)
    (hm : h.m = candidate 2 0)
local notation "u₀" => fusionUnitClass (C := C) ℂ

include hm in
/-- The exceptional algebra yields the rank-eight dimension list for the
dual with vacuum `(2,0)`. Indicator zero rules out the other factorization,
since its column `(0,1,1,2)` would have no distinct dual. -/
theorem eight_columns :
    ∃ e : Fin 8 ≃ SimpleClass C, e 0 = u₀ ∧ Row.r8.Realizes e ∧
      ∀ i, i ≠ 0 → h.pivot .eight (e i) = eightColumn i := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨L,mem,hist⟩ := h.spectrum .eight hm
  rw [candidates,List.mem_cons,List.mem_singleton] at mem
  rcases mem with rfl|rfl
  · let p : Column := ⟨0,1,1,2⟩
    let J := (univ.erase u₀).filter fun i => h.column .eight i = p
    have lone : #J = 1 := by
      simpa [bad, J, p] using (hist (fun v => if v = p then 1 else 0)).symm
    obtain ⟨i,hi⟩ := card_eq_one.mp lone
    have z : i ∈ J := hi ▸ mem_singleton_self i
    obtain ⟨y,t⟩ := mem_filter.mp z
    have q : (h.column .eight i).sign .eight = 0 := by rw [t]; decide
    obtain ⟨nu,ne,k⟩ := h.column_dual .eight hm i (mem_erase.mp y).1 q
    have dj : fusionDualClass ℂ i ∈ J :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨nu,mem_univ _⟩,k.trans t⟩
    rw [hi,mem_singleton] at dj
    exact (ne dj).elim
  let y (i : SimpleClass C) := if i = u₀ then lab 0 else h.column .eight i
  obtain ⟨e,he⟩ := identify lab y (fun f => by
    rw [form, hist f, ← sum_erase_add _ _ (mem_univ u₀)]
    have q : y u₀ = lab 0 := ite_eq_left rfl
    rw [q]
    exact congrArg (· + f (lab 0)) (sum_congr rfl fun i hi => by
      rw [show y i = h.column .eight i from ite_eq_right (mem_erase.mp hi).1]))
  have unit : e 0 = u₀ := by
    by_contra ne
    have b := (h.column_ok .eight hm (e 0) ne).2.2.2.1
    have g := he 0
    rw [show y (e 0) = h.column .eight (e 0) from ite_eq_right ne] at g
    rw [g] at b
    exact (lt_irrefl 0 b)
  have ne (i) (n : i ≠ 0) : e i ≠ u₀ := fun z => n (e.injective (z.trans unit.symm))
  have cols (i) (n : i ≠ 0) : h.column .eight (e i) = lab i :=
    (show y (e i) = h.column .eight (e i) from ite_eq_right (ne i n)).symm.trans (he i)
  refine ⟨e,unit,?_,?_⟩
  · change ∀ i : Fin 8, fusionFPDim ℂ (e i).rep = Row.r8.dim i
    intro i
    by_cases n : i = 0
    · subst i
      rw [unit,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
      change (1 : ℝ) = ((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) * φ
      norm_num
    have c : ∀ j : Fin 8, j ≠ 0 → (lab j).dim .eight = (Row.r8.a j,Row.r8.b j) := by decide
    rw [h.column_dimension .eight hm _ (ne i n), cols i n, c i n]
    rfl
  intro i n
  have q : ∀ j k, eightColumn j k =
      ![(lab j).r,(lab j).s,(lab j).t,(lab j).u] k := by decide
  funext k
  rw [q,← cols i n]
  fin_cases k <;> rfl

end CatLib.MoritaClassification.HeckeCenter
