/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Wenzl.Path
public import CatLib.YoungDiagram.AlcoveResidues

@[expose] public section
/-!
# Alcove diagrams as bead configurations

For `l = k + K` the residues of the numbers `β_i = μ_i + k - 1 - i` of an alcove diagram `μ` with
`k` rows form a bead configuration, and adding a cell inside the alcove is a move of a bead. The
configurations at the ends of the bead paths of length `n` are therefore the configurations of the
alcove diagrams with `n` cells, each coming from one diagram.

## Main results

* `CatLib.HeckeAlgebra.Wenzl.exists_move_of_edge`, `CatLib.HeckeAlgebra.Wenzl.exists_edge_of_movable`: covers
  of alcove diagrams are the moves.
* `CatLib.HeckeAlgebra.Wenzl.exists_label_finish`, `CatLib.HeckeAlgebra.Wenzl.exists_path_finish`: the ends of
  the paths of length `n` are the configurations of the alcove diagrams with `n` cells.
* `CatLib.HeckeAlgebra.Wenzl.exists_square`: two predecessors of an alcove diagram close up to a square
  of moves of two beads that are not adjacent.
-/

namespace CatLib.HeckeAlgebra

namespace Wenzl

open YoungDiagram

variable {k K m : ℕ}

/-- Diagrams in the level `l-k` alcove with `m` cells. -/
abbrev Alc (k l m : ℕ) := {μ : YoungDiagram // μ.card = m ∧ IsAlcove k (l-k) μ}

namespace Alc
noncomputable instance instFintype (n l m : ℕ) : Fintype (Alc n l m) :=
  ((finite_setOf_card m).subset (t := {μ : YoungDiagram | μ.card = m ∧ IsAlcove n (l-n) μ})
    (fun _ h => h.1)).fintype


variable (n l : ℕ)

/-- The branching graph adds one cell. -/
def edge (m : ℕ) (μ : Alc n l m) (ν : Alc n l (m+1)) : Prop := μ.1 ≤ ν.1

/-- An alcove diagram with `m + 1` cells contains one with `m` cells: the cell at the end of
the last of the rows of maximal length can be removed. -/
theorem exists_edge (hl : n < l) (m : ℕ) (μ : Alc n l (m + 1)) :
    ∃ μ' : Alc n l m, edge n l m μ' μ := by
  set ν := μ.1 with hν
  have hcard : ν.cells.card = m + 1 := μ.2.1
  have hpos : 0 < ν.rowLen 0 := by
    obtain ⟨x, hx⟩ : ν.cells.Nonempty := Finset.card_pos.1 (by omega)
    have h0 : (0, 0) ∈ ν := ν.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ((mem_cells _).1 hx)
    rw [mem_iff_lt_rowLen] at h0
    exact h0
  have hcol : 0 < ν.colLen (ν.rowLen 0 - 1) := by
    have h0 : (0, ν.rowLen 0 - 1) ∈ ν := by
      rw [mem_iff_lt_rowLen]
      omega
    rw [mem_iff_lt_colLen] at h0
    exact h0
  set c : ℕ × ℕ := (ν.colLen (ν.rowLen 0 - 1) - 1, ν.rowLen 0 - 1) with hc
  have hmem : c ∈ ν := by
    rw [hc, mem_iff_lt_colLen]
    omega
  have h₁ : (c.1 + 1, c.2) ∉ ν := by
    rw [hc, mem_iff_lt_colLen]
    simp only
    omega
  have h₂ : (c.1, c.2 + 1) ∉ ν := fun h => by
    have h0 : (0, c.2 + 1) ∈ ν := ν.up_left_mem (Nat.zero_le _) le_rfl h
    rw [mem_iff_lt_rowLen, hc] at h0
    simp only at h0
    omega
  have hle : ν.eraseCell c h₁ h₂ ≤ ν :=
    YoungDiagram.cells_subset_iff.mp (Finset.erase_subset _ _)
  refine ⟨⟨ν.eraseCell c h₁ h₂, ?_, colLen_zero_le_of_le hle |>.trans μ.2.2.1, ?_⟩, hle⟩
  · have h := Finset.card_erase_add_one ((mem_cells _).2 hmem)
    change (ν.cells.erase c).card = m
    omega
  · by_contra! hh
    set c' := (ν.eraseCell c h₁ h₂).rowLen (n - 1)
    have h2 : c' + (l - n) < ν.rowLen 0 := mem_iff_lt_rowLen.1 (hle (mem_iff_lt_rowLen.2 hh))
    have h1 : (n - 1, c') ∈ ν := mem_iff_lt_rowLen.2 (by have hν : ν.rowLen 0 ≤ ν.rowLen (n - 1) + (l - n) := μ.2.2.2; omega)
    have h3 : (n - 1, c') ∈ ν.eraseCell c h₁ h₂ := by
      change (n - 1, c') ∈ ν.cells.erase c
      refine Finset.mem_erase.2 ⟨fun e => ?_, (mem_cells _).2 h1⟩
      have : c' = ν.rowLen 0 - 1 := congrArg Prod.snd e
      omega
    exact lt_irrefl c' (mem_iff_lt_rowLen.1 h3)

variable {n l}

/-- Distinct predecessors of an alcove label have a common predecessor. -/
theorem exists_edge_edge_of_ne {m : ℕ} {μ₁ μ₂ : Alc n l (m + 1)} {ν : Alc n l (m + 2)}
    (h₁ : edge n l (m + 1) μ₁ ν) (h₂ : edge n l (m + 1) μ₂ ν) (hne : μ₁ ≠ μ₂) :
    ∃ κ : Alc n l m, edge n l m κ μ₁ ∧ edge n l m κ μ₂ := by
  have hlt : μ₁.1 < μ₁.1 ⊔ μ₂.1 := by
    refine lt_of_le_of_ne le_sup_left fun e => hne ?_
    have h3 : μ₂.1 ≤ μ₁.1 := by
      rw [e]
      exact le_sup_right
    exact (Subtype.ext (eq_of_le_of_card_le h3 (by rw [μ₁.2.1, μ₂.2.1]))).symm
  have h4 : (μ₁.1 ⊔ μ₂.1).card ≤ m + 2 := by
    have h5 : μ₁.1 ⊔ μ₂.1 ≤ ν.1 := sup_le h₁ h₂
    have h6 := Finset.card_le_card (cells_subset_iff.2 h5)
    have h7 : ν.1.cells.card = m + 2 := ν.2.1
    change (μ₁.1 ⊔ μ₂.1).cells.card ≤ m + 2
    omega
  have h8 := card_lt_card_of_lt hlt
  have h9 := card_sup_add_card_inf μ₁.1 μ₂.1
  rw [μ₁.2.1] at h8
  rw [μ₁.2.1, μ₂.2.1] at h9
  exact ⟨⟨_, by omega, μ₁.2.2.inf μ₂.2.2⟩, inf_le_left, inf_le_right⟩

end Alc

/-- The configuration of an alcove diagram with `m` cells. -/
def labelBeads (μ : Alc k (k + K) m) : Finset (ZMod (k + K)) := betaSet k (k + K) μ.1

/-- The diagram of a label is an alcove diagram of level `K`. -/
theorem isAlcove_label (μ : Alc k (k + K) m) : IsAlcove k K μ.1 := by
  have h : IsAlcove k (k + K - k) μ.1 := μ.2.2
  exact h.mono (Nat.add_sub_cancel_left k K).le

/-- Different alcove diagrams with the same number of cells have different configurations. -/
theorem labelBeads_injective : Function.Injective (labelBeads : Alc k (k + K) m → _) :=
  fun μ ν h => Subtype.ext ((isAlcove_label μ).eq_of_betaSet_eq (isAlcove_label ν)
    (μ.2.1.trans ν.2.1.symm) h)

/-- The configuration of the empty diagram is the start of all paths. -/
theorem betaSet_bot (k l : ℕ) : betaSet k l ⊥ = start l k := by
  have h : ∀ i, beta k (⊥ : YoungDiagram) i = k - 1 - i := fun i => by
    rw [beta, (isAlcove_bot 0 0).rowLen_eq_zero (Nat.zero_le i), zero_add]
  ext s
  simp only [mem_betaSet, start, Finset.mem_image, Finset.mem_range, h]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨k - 1 - i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨k - 1 - i, by omega, by rw [show k - 1 - (k - 1 - i) = i by omega]⟩

/-- The configuration of the only diagram without cells. -/
theorem labelBeads_zero (μ : Alc k (k + K) 0) : labelBeads μ = start (k + K) k := by
  rw [labelBeads, eq_bot_of_card_eq_zero μ.2.1, betaSet_bot]

/-- The cell by which a label exceeds a cover is added by the move of the bead at `β` of its
row. -/
theorem move_of_cells_eq_insert (hk : 2 ≤ k) {μ : Alc k (k + K) m} {ν : Alc k (k + K) (m + 1)}
    {c : ℕ × ℕ} (hc : c ∉ μ.1) (hν : ν.1.cells = insert c μ.1.cells) :
    Movable (labelBeads μ) (beta k μ.1 c.1 : ZMod (k + K)) ∧
      labelBeads ν = move (labelBeads μ) (beta k μ.1 c.1 : ZMod (k + K)) := by
  have hadd : μ.1.IsAddable c := isAddable_of_cells_eq_insert hc hν
  have hck : c.1 < k := ν.2.2.fst_lt ((mem_cells _).1 (hν ▸ Finset.mem_insert_self c _))
  refine ⟨⟨mem_betaSet.2 ⟨c.1, hck, rfl⟩, ?_⟩, ?_⟩
  · have h' :=
      ((isAlcove_label μ).isAlcove_iff_notMem_betaSet hk hadd hck hν).1 (isAlcove_label ν)
    rwa [Nat.cast_succ] at h'
  · rw [labelBeads, (isAlcove_label μ).betaSet_of_cells_eq_insert hadd hck hν, move,
      Nat.cast_add, Nat.cast_one]
    rfl

/-- A cover of alcove diagrams is a move of a bead. -/
theorem exists_move_of_edge (hk : 2 ≤ k) {μ : Alc k (k + K) m} {ν : Alc k (k + K) (m + 1)}
    (h : Alc.edge k (k + K) m μ ν) :
    ∃ a, Movable (labelBeads μ) a ∧ labelBeads ν = move (labelBeads μ) a := by
  obtain ⟨c, hc, hν, -, -⟩ := exists_cell_of_le_of_card h (by rw [ν.2.1, μ.2.1])
  exact ⟨_, move_of_cells_eq_insert hk hc hν⟩

/-- A move of a bead of an alcove diagram is a cover by an alcove diagram. -/
theorem exists_edge_of_movable (hk : 2 ≤ k) (μ : Alc k (k + K) m) {a : ZMod (k + K)}
    (h : Movable (labelBeads μ) a) :
    ∃ ν : Alc k (k + K) (m + 1),
      Alc.edge k (k + K) m μ ν ∧ labelBeads ν = move (labelBeads μ) a := by
  obtain ⟨i, hi, rfl⟩ := mem_betaSet.1 h.1
  have h' : ((beta k μ.1 i + 1 : ℕ) : ZMod (k + K)) ∉ betaSet k (k + K) μ.1 := by
    rw [Nat.cast_succ]
    exact h.2
  have hadd := isAddable_of_notMem_betaSet hi h'
  obtain ⟨ν, hcov, hν⟩ := hadd.exists_covBy
  have hal : IsAlcove k (k + K - k) ν := by
    rw [Nat.add_sub_cancel_left]
    exact ((isAlcove_label μ).isAlcove_iff_notMem_betaSet hk hadd hi hν).2 h'
  refine ⟨⟨ν, by rw [(covBy_iff.1 hcov).2, μ.2.1], hal⟩, (covBy_iff.1 hcov).1, ?_⟩
  rw [labelBeads,
    (isAlcove_label μ).betaSet_of_cells_eq_insert hadd hi hν, move, Nat.cast_add, Nat.cast_one]
  rfl

/-- The end of every path is the configuration of an alcove diagram. -/
theorem exists_label_finish (hk : 2 ≤ k) :
    ∀ (n : ℕ) (p : Path (k + K) k n), ∃ μ : Alc k (k + K) n, labelBeads μ = p.finish
  | 0, p => by
    refine ⟨⟨⊥, card_bot, isAlcove_bot k _⟩, ?_⟩
    rw [labelBeads_zero]
    rfl
  | n + 1, p => by
    obtain ⟨μ, hμ⟩ := exists_label_finish hk n p.init
    obtain ⟨ν, -, hν⟩ := exists_edge_of_movable hk μ (a := p.last) (hμ ▸ p.movable_last)
    refine ⟨ν, ?_⟩
    rw [hν, hμ, ← Path.finish_snoc _ _ p.movable_last]
    exact congrArg Path.finish (snocEquiv.apply_symm_apply p)

/-- Every alcove diagram is the end of a path. -/
theorem exists_path_finish (hk : 2 ≤ k) (hK : 0 < K) :
    ∀ (n : ℕ) (μ : Alc k (k + K) n), ∃ p : Path (k + K) k n, p.finish = labelBeads μ
  | 0, μ => ⟨⟨Fin.elim0, fun i => i.elim0⟩, (labelBeads_zero μ).symm⟩
  | n + 1, μ => by
    obtain ⟨κ, hκ⟩ := Alc.exists_edge k (k + K) (by omega) n μ
    obtain ⟨p, hp⟩ := exists_path_finish hk hK n κ
    obtain ⟨a, ha, hμ⟩ := exists_move_of_edge hk hκ
    exact ⟨p.snoc a (hp ▸ ha), by rw [Path.finish_snoc, hp, hμ]⟩

/-- Two different predecessors of an alcove diagram have a common predecessor, from which they
are reached by the moves of two beads that are not adjacent. -/
theorem exists_square (hk : 2 ≤ k) {μ₁ μ₂ : Alc k (k + K) (m + 1)}
    {ν : Alc k (k + K) (m + 2)} (h₁ : Alc.edge k (k + K) (m + 1) μ₁ ν)
    (h₂ : Alc.edge k (k + K) (m + 1) μ₂ ν) (hne : μ₁ ≠ μ₂) :
    ∃ (κ : Alc k (k + K) m) (a b : ZMod (k + K)), b ≠ a + 1 ∧ a ≠ b + 1 ∧
      Movable (labelBeads κ) a ∧ labelBeads μ₁ = move (labelBeads κ) a ∧
      Movable (labelBeads κ) b ∧ labelBeads μ₂ = move (labelBeads κ) b ∧
      Movable (labelBeads μ₁) b ∧ labelBeads ν = move (labelBeads μ₁) b := by
  obtain ⟨κ, g₁, g₂⟩ := Alc.exists_edge_edge_of_ne h₁ h₂ hne
  obtain ⟨a, ha, e₁⟩ := exists_move_of_edge hk g₁
  obtain ⟨b, hb, e₂⟩ := exists_move_of_edge hk g₂
  have hab : a ≠ b := fun e => hne (labelBeads_injective (by rw [e₁, e₂, e]))
  have hba₁ : b ≠ a + 1 := fun e => ha.2 (e ▸ hb.1)
  have hab₁ : a ≠ b + 1 := fun e => hb.2 (e ▸ ha.1)
  have hb₁ : Movable (labelBeads μ₁) b := by
    rw [e₁]
    refine ⟨mem_move.2 (Or.inr ⟨hab.symm, hb.1⟩), fun h => ?_⟩
    rcases mem_move.1 h with e | ⟨-, e⟩
    · exact hab (add_right_cancel e).symm
    · exact hb.2 e
  have ha₂ : Movable (labelBeads μ₂) a := by
    rw [e₂]
    refine ⟨mem_move.2 (Or.inr ⟨hab, ha.1⟩), fun h => ?_⟩
    rcases mem_move.1 h with e | ⟨-, e⟩
    · exact hab (add_right_cancel e)
    · exact ha.2 e
  obtain ⟨ν', f₁, e'⟩ := exists_edge_of_movable hk μ₁ hb₁
  obtain ⟨ν'', f₂, e''⟩ := exists_edge_of_movable hk μ₂ ha₂
  have hνν : ν' = ν'' := labelBeads_injective (by
    rw [e', e'', e₁, e₂, move_comm hba₁ hab₁])
  have hlt : μ₁.1 < μ₁.1 ⊔ μ₂.1 := by
    refine lt_of_le_of_ne le_sup_left fun e => hne ?_
    have h3 : μ₂.1 ≤ μ₁.1 := e ▸ le_sup_right
    exact (Subtype.ext (eq_of_le_of_card_le h3 (by rw [μ₁.2.1, μ₂.2.1]))).symm
  have hcard := card_lt_card_of_lt hlt
  rw [μ₁.2.1] at hcard
  have s₁ : μ₁.1 ⊔ μ₂.1 = ν.1 :=
    eq_of_le_of_card_le (sup_le h₁ h₂) (by rw [ν.2.1]; omega)
  have s₂ : μ₁.1 ⊔ μ₂.1 = ν'.1 :=
    eq_of_le_of_card_le (sup_le f₁ (hνν ▸ f₂)) (by rw [ν'.2.1]; omega)
  have hν : ν = ν' := Subtype.ext (s₁.symm.trans s₂)
  exact ⟨κ, a, b, hba₁, hab₁, ha, e₁, hb, e₂, hb₁, hν ▸ e'⟩

end Wenzl

end CatLib.HeckeAlgebra
