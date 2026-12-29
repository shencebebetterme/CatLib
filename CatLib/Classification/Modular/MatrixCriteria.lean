/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:24:34 +08:00
-/
module

public import CatLib.Modular.PointedRows
public import CatLib.Modular.Transitive.EvenMatrices
public import CatLib.Classification.Modular.Categorical

/-! # Extracting numerical matrix tests from a classification up to relabeling

A bijection of multiplication tables must preserve the vacuum. Numbering
the proposed matrices by that same bijection lets the categorical
recognition theorems test their numerical entries.
-/

@[expose] public section
noncomputable section
open CatLib
namespace ModularData.IsCongruenceData
variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I}
    {one : I} {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

theorem dim_sq_of_invertible (h : IsCongruenceData N dual one S d θ D γ) {i : I}
    (hi : IsInvertibleLabel N dual one i) : d i ^ 2 = 1 := by
  have he := h.d_mulLabel (h.isInvertibleLabel_dual hi) i
  rw [h.mulLabel_dual_left hi, h.pre.hd1, h.pre.hddual, ← pow_two] at he
  exact he.symm

end ModularData.IsCongruenceData

namespace CatLib.ModularDatum
open CategoryTheory FusionCenter
variable {I : Type*} {u : I} {S : Matrix I I ℂ} {T : I → ℂ}

/-- Number a finite set with any distinguished label in the first position. -/
theorem vacuum_numbering {n : ℕ} [NeZero n] (a : I) (h : Nat.card I = n) :
    ∃ e : Fin n ≃ I, e 0 = a := by
  classical
  let : Finite I := Nat.finite_of_card_ne_zero (h.trans_ne (NeZero.ne n))
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card] at h
  let p := (Fintype.equivFinOfCardEq h).symm
  exact ⟨p.trans (Equiv.swap (p 0) a), Equiv.swap_apply_left _ _⟩

theorem number_table {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] (f : I ≃ SimpleClass C)
    (hu : f u = fusionUnitClass k) {n : ℕ} {N : FusionTable n} {a : Fin n} {d : Fin n → Fin n}
    (laws : N.Laws a d) (hN : FusionTable.Relabels (categoryRule k C) N) :
    ∃ e : Fin n ≃ I, e a = u ∧ categoryTable k (e.trans f) = N := by
  obtain ⟨p,hp⟩ := hN.symm
  have tab : categoryTable k p = N :=
    funext fun i => funext fun j => funext fun m => (hp i j m).symm
  exact ⟨p.trans f.symm,f.symm_apply_eq.mpr ((laws.simple_labels k p tab).1.trans hu.symm),
    by rw [show (p.trans f.symm).trans f = p by ext; simp,tab]⟩

variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (f : I ≃ SimpleClass C)
    (hu : f u = fusionUnitClass ℂ) (hs : ∀ i j, r.sMatrix ℂ (f i) (f j) = S i j)
    (ht : ∀ i, twistScalar ℂ r (f i) = (T i)⁻¹)

omit [Fintype (SimpleClass C)] in
include hu hs in
theorem pointed_rows_of_dimensions [Fintype I] (m : JointRealizable u S T)
    (hd : ∀ i, ribbonSimpleDimension r i ^ 2 = 1) : PointedRows u S T := by
  apply jointRealizable_pointed_iff_rows.mp
  refine ⟨m,fun i => ?_⟩
  rw [← hs,hu,sMatrix_vacuum_over]
  exact hd _

include hu hs ht in
theorem even_entries_of_relabels {k : ℕ} (odd : k % 2 = 1) (pos : 3 ≤ k)
    (hN : FusionTable.Relabels (categoryRule ℂ C) (SlTwo.evenTable k)) :
    ∃ e : Fin (k/2+1) ≃ I, e 0 = u ∧
      EvenEntries k e S T (T (e ⟨1, by omega⟩) ^ ((k+3)/2)) := by
  obtain ⟨e,eu,tab⟩ := number_table f hu (SlTwo.evenTable_laws k) hN
  obtain ⟨z,hz⟩ := EvenEntries.of_table (e := e) odd pos r f tab hs ht
  exact ⟨e,eu,hz.parameter odd pos ▸ hz⟩

end CatLib.ModularDatum
