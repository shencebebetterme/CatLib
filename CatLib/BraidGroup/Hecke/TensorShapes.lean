/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected arguments adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Seminormal.Specht
public import CatLib.BraidGroup.Hecke.TensorAnnihilator
public import CatLib.BraidGroup.Hecke.TensorSign
public import CatLib.RepresentationTheory.FamilySplit
public import CatLib.YoungDiagram.Reading

/-! # The Specht blocks in tensor space

A column longer than the alphabet forces the corresponding antisymmetric
space to vanish. Conversely, when all columns fit, the projector of the
row reading tableau acts nontrivially on its row word.
-/

@[expose] public section
noncomputable section
namespace CatLib.HeckeAlgebra.Seminormal
open WordOperators
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type*} [Field k] {q : k} {n N : ℕ} (hq : IsGeneric q)
attribute [local instance] fintypeYD

/-- A generator whose two entries occur in the same column acts by the sign
character on the corresponding column of matrix units. -/
theorem T_mul_unit_of_col (μ : YD n) (t : Std μ.1.cells n) (i : Fin (n - 1))
    (ht : (t.1 (posL i)).2 = (t.1 (posR i)).2) :
    let e := SimpleFamily.unit (Specht.basis hq) (Specht.action_surjective hq n) μ t t
    T (q - 1) q i * e = -e := by
  apply (Specht.action_bijective hq n).injective
  rw [map_mul, map_neg, SimpleFamily.action_unit]
  funext ν
  rw [Pi.mul_apply, Pi.neg_apply]
  rcases eq_or_ne ν μ with rfl | h
  · rw [Pi.single_eq_same]
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, SimpleFamily.action_apply, LinearMap.neg_apply,
      LinearMap.smulRight_apply, smul_comm, Specht.T_smul]
    change _ • sop q _ _ i (Finsupp.single t 1) = -(_ • Finsupp.single t 1)
    rw [sop_single_of_col hq (ordConnected_cells ν.1) i t ht, smul_neg]
  · rw [Pi.single_eq_of_ne h, mul_zero, neg_zero]

variable (s : k) (hs : s * s = q)
local notation "ψ" => WordOperators.rep (I := Fin N) q s (fun _ => q) hs (fun _ => Or.inl rfl) n

/-- Only the blocks whose first column fits the alphabet can act on words. -/
theorem rep_eq_zero_of_specht {x : HeckeAlgebra k (q - 1) q n}
    (hx : ∀ μ : YD n, μ.1.colLen 0 ≤ N → yrep hq μ x = 0) :
    ψ x = 0 := by
  apply SimpleFamily.map_eq_zero_of_vanishing (Specht.basis hq) (Specht.action_surjective hq n) ψ
    (fun r hr => by
      have he : r = 0 := (Specht.action_bijective hq n).injective (hr.trans (map_zero _).symm)
      rw [he, map_zero])
  intro μ
  by_cases hm : μ.1.colLen 0 ≤ N
  · left
    exact hx μ hm
  right
  obtain ⟨U, hU, hcol⟩ := YoungDiagram.exists_std_colReading μ.1 μ.2
  have hbox (j : Fin n) (hj : j.val ≤ N) : U.box j = (j.val, 0) :=
    U.box_of_colReading hcol j (by
      rw [hU]
      exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  have hN : N < n := by
    obtain ⟨j, hj⟩ := YoungDiagram.Std.mem_shape.mp (show ((N, 0) : ℕ × ℕ) ∈ U.shape by
      rw [hU]
      exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    have h1 := U.isStdSeq.fst_le j
    rw [hj] at h1
    exact lt_of_le_of_lt h1 j.isLt
  let t := (stdEquiv μ.1 n).symm ⟨U, hU⟩
  refine ⟨t, LinearMap.ext fun y => ?_⟩
  rw [LinearMap.zero_apply]
  apply eq_zero_of_op_eq_neg (s := s) hq.ne_zero hq.one_add_ne_zero (Fintype.card_fin N).le hN
  intro i hi
  have ht : (t.1 (posL i)).2 = (t.1 (posR i)).2 := by
    change (U.box (posL i)).2 = (U.box (posR i)).2
    rw [hbox _ (by exact hi.le), hbox _ (by exact hi)]
  rw [← WordOperators.rep_T q s (fun _ : Fin N => q) hs (fun _ => Or.inl rfl),
    ← Module.End.mul_apply, ← map_mul, T_mul_unit_of_col hq μ t i ht, map_neg, LinearMap.neg_apply]

/-- If a diagram fits the alphabet, one word of this weight detects
the action of every Hecke element on the row reading tableau. -/
theorem exists_row_word (μ : YD n) (hN : μ.1.colLen 0 ≤ N) :
    ∃ (t : Std μ.1.cells n) (r : Fin n → Fin N),
      (∀ a : Fin N, (Finset.univ.filter fun j => r j = a).card = μ.1.rowLen a) ∧
      ∀ x, ψ x (bas r) = 0 → yrep hq μ x (Finsupp.single t 1) = 0 := by
  obtain ⟨U, hU, hrow⟩ := YoungDiagram.exists_std_rowReading μ.1 μ.2
  have hlt : ∀ j : Fin n, (U.box j).1 < N := fun j =>
    lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1 (U.shape.isLowerSet
      (show (((U.box j).1, 0) : ℕ × ℕ) ≤ U.box j from ⟨le_rfl, Nat.zero_le _⟩)
      (YoungDiagram.Std.mem_shape.2 ⟨j, rfl⟩))) (hU ▸ hN)
  let r : Fin n → Fin N := fun j => ⟨(U.box j).1, hlt j⟩
  have hr : Monotone r := by
    intro i j hij
    rcases hij.lt_or_eq with h | rfl
    · rcases hrow i j h with h' | h'
      · exact Fin.le_def.2 h'.le
      · exact Fin.le_def.2 h'.1.le
    · exact le_rfl
  let t := (stdEquiv μ.1 n).symm ⟨U, hU⟩
  refine ⟨t, r, fun a => ?_, fun x hx => ?_⟩
  · rw [YoungDiagram.rowLen_eq_card]
    refine Finset.card_bij (fun j _ => U.box j) (fun j hj => ?_)
      (fun i _ j _ h => U.isStdSeq.1 h) fun c hc => ?_
    · rw [YoungDiagram.mem_row_iff, ← hU]
      exact ⟨YoungDiagram.Std.mem_shape.2 ⟨j, rfl⟩,
        congrArg Fin.val (Finset.mem_filter.1 hj).2⟩
    · rw [YoungDiagram.mem_row_iff, ← hU, YoungDiagram.Std.mem_shape] at hc
      obtain ⟨⟨j, rfl⟩, hj⟩ := hc
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext hj⟩, rfl⟩
  · have hs0 : s ≠ 0 := fun e => hq.ne_zero (by rw [← hs, e, mul_zero])
    have hmem := mem_rowIdeal_of_rep_bas_eq_zero q s hs hs0 hr hx
    clear hx
    unfold rowIdeal at hmem
    induction hmem using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, ha, rfl⟩ := hw
      have ht : (t.1 (posL a)).1 = (t.1 (posR a)).1 := congrArg Fin.val ha
      rw [map_sub, LinearMap.sub_apply, yrep, rep_T, sop_single_of_row hq
        (ordConnected_cells μ.1) a t ht, AlgHom.commutes, Module.algebraMap_end_apply, sub_self]
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]

/-- The kernel of the Hecke action on tensor space is exactly the sum
of the blocks labelled by diagrams with more rows than letters. -/
theorem rep_eq_zero_iff_specht (x : HeckeAlgebra k (q - 1) q n) :
    ψ x = 0 ↔ ∀ μ : YD n, μ.1.colLen 0 ≤ N → yrep hq μ x = 0 := by
  refine ⟨fun hx μ hμ => ?_, rep_eq_zero_of_specht hq s hs⟩
  obtain ⟨t, r, _, h⟩ := exists_row_word hq s hs μ hμ
  refine hom_ext_single fun u => ?_
  obtain ⟨y, hy, _⟩ := (mem_realized hq μ (mu u t)).mp
    (by rw [realized_eq_top]; exact Submodule.mem_top)
  have hz := h (x * y) (by rw [map_mul, hx, zero_mul, LinearMap.zero_apply])
  rw [map_mul, Module.End.mul_apply, hy, mu_single, ite_eq_left rfl] at hz
  exact hz

end CatLib.HeckeAlgebra.Seminormal
