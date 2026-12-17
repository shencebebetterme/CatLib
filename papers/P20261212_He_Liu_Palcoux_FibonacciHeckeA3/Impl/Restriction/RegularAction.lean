/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.PivotSpectrum
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.PairTrace
public import CatLib.FusionCategory.FibonacciAction
public import CatLib.FusionCategory.Pointed.Rank

/-! # The Fibonacci actions in the rank-twenty-four dual

The four-pivot coordinates give all nonunit dimensions, second indicators,
and regular traces. In particular the product of two distinct Fibonacci
generators has trace four or six. Only a single type of column permits
the larger value.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction FourPivot Finset
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
attribute [local instance] centerRigid fusionCategory_center

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (h : HeckeCenter C)
    (hm : h.m = candidate 0 0)
local notation "u₀" => fusionUnitClass (C := C) ℂ
local notation "F" => simpleFusionMatrix (C := C) ℂ

/-- Coordinate pair of the simple dimension, including the unit. -/
def wt (i : SimpleClass C) : Weight :=
  if i = u₀ then (1,0) else (h.column .regular i).dim .regular

include hm in
theorem wt_dim (i : SimpleClass C) :
    fusionFPDim ℂ i.rep = (h.wt i).1 + (h.wt i).2 * φ := by
  by_cases hi : i = u₀
  · subst i
    rw [fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
    simp [wt]
  rw [wt,ite_eq_right hi]
  exact h.column_dimension .regular hm i hi

include hm in
theorem wt_gap (i : SimpleClass C) (hi : i ≠ u₀) : φ ≤ fusionFPDim ℂ i.rep := by
  let := SimpleClass.fintype ℂ C
  have ok := (h.column_ok .regular hm i hi).2.2.2.1
  have one : 1 ≤ (h.wt i).2 := by
    rw [wt,ite_eq_right hi,Column.dim]
    dsimp only
    omega
  rw [h.wt_dim hm]
  have b : (1 : ℝ) ≤ (h.wt i).2 := by exact_mod_cast one
  nlinarith [Real.goldenRatio_pos, Nat.cast_nonneg (α := ℝ) (h.wt i).1]

include hm in
theorem wt_phi (i : SimpleClass C) (a : h.wt i = (0,1)) :
    fusionFPDim ℂ i.rep = φ := by rw [h.wt_dim hm,a]; simp

include hm in
theorem wt_selfdual (i : SimpleClass C) (a : h.wt i = (0,1)) :
    Nonempty (i.repᘁ ≅ i.rep) := by
  have hi : i ≠ u₀ := by intro z; simp [z,wt] at a
  rw [wt,ite_eq_right hi,Column.dim,Prod.mk.injEq] at a
  have s := h.pivot_inequality .regular hm i hi
  have sig : (h.column .regular i).sign .regular = 1 := by
    simp only [Column.sign,column] at a ⊢
    omega
  by_contra z
  have q := secondIndicator_of_not_selfDual h.p i.rep
    (fun v => z (v.map Iso.symm))
  rw [h.column_indicator .regular hm i hi,sig,Int.cast_one] at q
  exact one_ne_zero q

variable [Fintype (SimpleClass C)]

include hm in
theorem fib (i : SimpleClass C) (a : h.wt i = (0,1)) : IsFibonacciAction (F i) := by
  let := regularLinearModuleCategory (C := C) ℂ
  obtain ⟨sd⟩ := h.wt_selfdual hm i a
  have unit (j : SimpleClass C) (inv : IsTensorInvertible j.rep) : j = u₀ := by
    by_contra ne
    have q := h.wt_gap hm j ne
    rw [fusionFPDim_rep_of_invertible ℂ j inv] at q
    exact Real.one_lt_goldenRatio.not_ge q
  obtain ⟨sq⟩ := fibonacci_tensor_square ℂ sd (h.wt_phi hm i a) unit
  exact moduleActionMatrix_isFibonacci ℂ
    (IsMultifusionCategory.semisimple (k := ℂ) (C := C)) sd sq

include hm in
theorem matchingPartner (i : SimpleClass C) (a : h.wt i = (0,1)) (j : SimpleClass C) (z : F i j j = 0) :
    h.wt ((h.fib hm i a).partner j) = increase (h.wt j) := by
  have hF := h.fib hm i a
  have ev (l : SimpleClass C) :
      ∑ k : SimpleClass C, (F i l k : ℝ) * fusionFPDim ℂ k.rep = φ * fusionFPDim ℂ l.rep := by
    rw [← h.wt_phi hm i a, ← fusionFPDim_tensor, fusionFPDim_sum_simples ℂ (i.rep ⊗ l.rep)]
    apply sum_congr rfl
    intro k _
    rw [hF.symm l k]
    change ((Module.finrank ℂ (k.rep ⟶ i.rep ⊗ l.rep) : ℤ) : ℝ) * _ = _
    rw [Int.cast_natCast]
  have q := hF.partner_weight (d := fun k => fusionFPDim ℂ k.rep) ev z
  rw [h.wt_dim hm,h.wt_dim hm j] at q
  have eq : ((h.wt (hF.partner j)).1 : ℝ) + (h.wt (hF.partner j)).2 * φ =
      ((increase (h.wt j)).1 : ℝ) + (increase (h.wt j)).2 * φ := by
    rw [q]
    simp only [increase,Nat.cast_add]
    linear_combination ((h.wt j).2 : ℝ) * Real.goldenRatio_sq
  exact Prod.ext (GoldenRatio.coeff_nat eq).1 (GoldenRatio.coeff_nat eq).2

include hm in
theorem regular_trace (i : SimpleClass C) (hi : i ≠ u₀) :
    (F i).trace = 6 * (h.column .regular i).r + 8 * (h.column .regular i).s +
      (h.column .regular i).t + 4 * (h.column .regular i).u := by
  let := Fintype.ofEquiv (Fin 29) h.e
  have eq : (F i).trace = ∑ j, (coeff (h.e j) i : ℤ) * h.m j := by
    have g := induction_gram_tensor i u₀
    change ∑ b, coeff b i * vacuum b = _ at g
    rw [← h.e.sum_comp] at g
    change ∑ j, coeff (h.e j) i * h.m j = _ at g
    simp_rw [← Nat.cast_mul, ← Nat.cast_sum]
    rw [g, Nat.cast_sum,Matrix.trace]
    refine sum_congr rfl fun j _ => ?_
    let e : j.rep ⊗ (u₀).rep ≅ j.rep := j.rep ◁ᵢ fusionUnitClassRepIso ℂ ≪≫ ρ_ j.rep
    exact congrArg (Nat.cast : ℕ → ℤ) ((simple_hom_finrank_swap ℂ j.rep _).trans
      (Linear.homCongr ℂ (Iso.refl _) e.symm).finrank_eq)
  have cert : ∀ r, ∑ j, FourPivot.regular.V r j * (candidate 0 0 j : ℤ) =
      ![6,8,1,4] r := by decide +kernel
  rw [eq]
  simp_rw [h.pivot_span .regular hm _ _ hi, hm, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_right_comm _ _ (↑(candidate 0 0 _) : ℤ), ← sum_mul, cert]
  rw [Fin.sum_univ_four]
  simp [column]

include hm in
theorem trace_four (i : SimpleClass C) (di : fusionFPDim ℂ i.rep = φ^2)
    (ns : h.column .regular i ≠ special) : (F i).trace = 4 := by
  have hi : i ≠ u₀ := by
    intro z
    rw [z,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,Real.goldenRatio_sq] at di
    linarith [Real.goldenRatio_pos]
  have q : ((h.wt i).1 : ℝ) + (h.wt i).2 * φ = ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * φ := by
    rw [← h.wt_dim hm,di,Real.goldenRatio_sq]
    norm_num
    ring
  have v := GoldenRatio.coeff_nat q
  rw [wt,ite_eq_right hi,Column.dim] at v
  rw [h.regular_trace hm i hi]
  let c := h.column .regular i
  have x' (v : Column) (hn : v ≠ special)
      (w : v.r+v.t+v.u-v.s = 1 ∧ v.r+2*v.t+v.u = 1) :
      v.r = 0 ∧ v.s = 0 ∧ v.t = 0 ∧ v.u = 1 := by
    cases v
    simp only [special,ne_eq,Column.mk.injEq] at w hn ⊢
    omega
  have x := x' c ns v
  change 6 * (c.r : ℤ) + 8 * c.s + c.t + 4 * c.u = 4
  rw [x.1,x.2.1,x.2.2.1,x.2.2.2]
  norm_num

include hm in
/-- Two distinct golden generators give a simple product of dimension
`φ²`, so its regular matrix is another basis matrix. -/
theorem phi_product (i j : SimpleClass C) (a : h.wt i = (0,1)) (b : h.wt j = (0,1))
    (ne : j ≠ i) : ∃ k : SimpleClass C, fusionFPDim ℂ k.rep = φ ^ 2 ∧ F i * F j = F k := by
  obtain ⟨sd⟩ := h.wt_selfdual hm i a
  have n : ¬ Nonempty (i.rep ≅ j.rep) := by
    intro e
    have q := SimpleClass.of_eq_iff.mpr e
    rw [SimpleClass.of_rep, SimpleClass.of_rep] at q
    exact ne q.symm
  obtain ⟨ts,dim⟩ := simple_tensor_goldenRatio ℂ sd n (h.wt_phi hm i a) (h.wt_phi hm j b)
    (h.wt_gap hm)
  let k := SimpleClass.of (i.rep ⊗ j.rep)
  let e : k.rep ≅ i.rep ⊗ j.rep := SimpleClass.repOfIso _
  refine ⟨k, (fusionFPDim_iso ℂ e).trans dim, ?_⟩
  have q : fusionMatrix ℂ k.rep = fusionMatrix ℂ (i.rep ⊗ j.rep) := by
    ext r s
    exact fusionMultiplicity_congr ℂ e (Iso.refl _) (Iso.refl _)
  rw [simpleFusionMatrix, simpleFusionMatrix, simpleFusionMatrix, q,
    fusionMatrix_tensor, map_mul]

include hm in
/-- If the number of golden objects exceeds the number of trace-six
columns by more than one, some pair has product of trace four. -/
theorem small_pair
    (many : #{i ∈ univ.erase u₀ | h.column .regular i = special} + 1 <
      #{i | h.wt i = (0,1)}) :
    ∃ i j, h.wt i = (0,1) ∧ h.wt j = (0,1) ∧ i ≠ j ∧ (F i * F j).trace = 4 := by
  let G := univ.filter fun i => h.wt i = (0,1)
  let J := {i ∈ univ.erase u₀ | h.column .regular i = special}
  change #J + 1 < #G at many
  have mem (j) : j ∈ G ↔ h.wt j = (0,1) := by simp [G]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #G by omega)
  have a := (mem i).mp hi
  have other (j) (hj : j ∈ G.erase i) :
      ∃ k : SimpleClass C, fusionFPDim ℂ k.rep = φ^2 ∧ F i * F j = F k :=
    h.phi_product hm i j a ((mem j).mp (mem_erase.mp hj).2) (mem_erase.mp hj).1
  let : Nonempty (SimpleClass C) := ⟨i⟩
  choose! p hp using other
  have inj : Set.InjOn p (G.erase i : Finset _) := by
    intro x hx y hy eq
    have f : F i * F x = F i * F y := by rw [(hp _ hx).2,(hp _ hy).2,eq]
    apply (simpleFusionMatrix_linearIndependent ℂ).injective
    have g := congrArg (F i * ·) f
    rw [← mul_assoc,← mul_assoc, (h.fib hm i a).quadratic, add_mul, add_mul, one_mul, one_mul,
      f] at g
    exact add_right_cancel g
  have ex : ∃ j ∈ G.erase i, p j ∉ J := by
    by_contra! bad
    have l := card_le_card_of_injOn p bad inj
    rw [card_erase_of_mem hi] at l
    omega
  obtain ⟨j,hj,hp'⟩ := ex
  obtain ⟨dim,eq⟩ := hp j hj
  have ne : p j ≠ u₀ := by
    intro q
    rw [q,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,Real.goldenRatio_sq] at dim
    linarith [Real.goldenRatio_pos]
  have ns : h.column .regular (p j) ≠ special :=
    fun q => hp' (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,q⟩)
  exact ⟨i,j,a,(mem j).mp (mem_erase.mp hj).2,(mem_erase.mp hj).1.symm, by
    rw [eq,h.trace_four hm _ dim ns]⟩

end CatLib.MoritaClassification.HeckeCenter
