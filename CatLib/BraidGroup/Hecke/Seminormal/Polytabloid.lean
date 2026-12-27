/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.RowStabilizer
public import CatLib.BraidGroup.Hecke.Seminormal.Specht
public import CatLib.YoungDiagram.TabloidMap
public import CatLib.YoungDiagram.Reading
public import Mathlib.RepresentationTheory.Character

@[expose] public section
/-! # The seminormal representation at one

At parameter one the row and column tableaux transform by the trivial
and sign characters respectively. Averaging the row tableau gives an
explicit equivalence with the classical polytabloid representation. -/

noncomputable section
namespace YoungDiagram
variable (μ : YoungDiagram)
/-- A standard tableau of shape `μ` gives a numbering of the cells of `μ`. -/
theorem exists_numbering_of_std (P : Std μ.cells.card) (hP : P.shape = μ) :
    ∃ t : μ.cells ≃ Fin μ.cells.card, ∀ a, (t.symm a).1 = P.box a := by
  have hmem : ∀ a, P.box a ∈ μ.cells := fun a => by
    have h : P.box a ∈ P.shape := Std.mem_shape.2 ⟨a, rfl⟩
    rw [hP] at h
    exact (mem_cells _).2 h
  refine ⟨(Equiv.ofBijective (fun a => (⟨P.box a, hmem a⟩ : μ.cells)) ?_).symm, fun a => rfl⟩
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun a b h => P.isStdSeq.1 (congrArg Subtype.val h), by simp⟩

end YoungDiagram

namespace CatLib.HeckeAlgebra.Seminormal
open WordOperators MonoidAlgebra Equiv AdjacentRelations
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem isGeneric_one {k : Type*} [Field k] [CharZero k] : IsGeneric (1 : k) :=
  ⟨one_ne_zero, fun d hd => by simp [qInt, hd]⟩

variable {q : ℚ} (hq : q = 1) (hg : IsGeneric q) (μ : YoungDiagram)
local notation "N" => μ.cells.card
local notation "θ" => permAlgEquiv (n := N) (q-1) q (sub_eq_zero.mpr hq) hq
local notation "Y" => yrep hg (Subtype.mk μ rfl : YD N)

/-- An equivariant equivalence with the span of the polytabloids. -/
theorem exists_polytabloidEquiv :
    ∃ e : (μ.spechtSubrep ℚ).toSubmodule ≃ₗ[ℚ] (Std μ.cells N →₀ ℚ),
      ∀ g y, e ((μ.spechtSubrep ℚ).toRepresentation g y) =
        Y ((θ).symm (of ℚ _ g)) (e y) := by
  let σ := (Y).comp (θ).symm.toAlgHom
  have hσ : Function.Surjective σ := by
    intro z
    obtain ⟨x, hx, -⟩ := (mem_realized hg (⟨μ, rfl⟩ : YD N) z).mp
      (by rw [realized_eq_top]; trivial)
    exact ⟨θ x, (congrArg Y ((θ).symm_apply_apply x)).trans hx⟩
  have hs (i : Fin (N-1)) : σ (of ℚ _ (transposition N i)) = sop q μ.cells N i := by
    have e : θ (T (q-1) q i) = of ℚ _ (transposition N i) := toPermAlgebra_T _ _ _ _ _
    change Y ((θ).symm _) = _
    rw [← e, AlgEquiv.symm_apply_apply]
    exact rep_T _ _ _
  obtain ⟨P, hP, hr⟩ := μ.exists_std_rowReading (rfl : μ.card = N)
  obtain ⟨Q, hQ, hc⟩ := μ.exists_std_colReading (rfl : μ.card = N)
  obtain ⟨s, es⟩ := μ.exists_numbering_of_std P hP
  obtain ⟨t, et⟩ := μ.exists_numbering_of_std Q hQ
  let p := (stdEquiv μ N).symm ⟨P, hP⟩
  let u := (stdEquiv μ N).symm ⟨Q, hQ⟩
  have hrow : Monotone (μ.tabloid s) := by
    intro i j hij
    rw [YoungDiagram.tabloid, YoungDiagram.tabloid, es, es]
    rcases hij.lt_or_eq with h|rfl
    · exact (hr i j h).elim (·.le) (fun h => h.1.le)
    · exact le_rfl
  have hcol : Monotone (μ.entryCol t) := by
    intro i j hij
    rw [YoungDiagram.entryCol, YoungDiagram.entryCol, et, et]
    rcases hij.lt_or_eq with h|rfl
    · exact (hc i j h).elim (·.le) (fun h => h.1.le)
    · exact le_rfl
  refine μ.exists_spechtEquiv σ hσ s t (Finsupp.single p 1) (Finsupp.single u 1)
    (by simp) (by simp) ?_ ?_
  · intro g hg'
    simpa only [MonoidHom.one_apply, one_smul] using
      stabilizer_action hrow σ 1 (Finsupp.single p 1) (fun i hi => by
        rw [YoungDiagram.tabloid, YoungDiagram.tabloid, es, es] at hi
        rw [hs, sop_single_of_row hg (ordConnected_cells μ) i p hi, MonoidHom.one_apply, hq])
        g hg'
  · refine stabilizer_action hcol σ (YoungDiagram.signRat N) _ ?_
    intro i hi
    rw [YoungDiagram.entryCol, YoungDiagram.entryCol, et, et] at hi
    rw [hs, sop_single_of_col hg (ordConnected_cells μ) i u hi, transposition_eq_swap]
    have hl : (posL i : Fin N) ≠ posR i := by simp [Fin.ext_iff, posL, posR]
    simp [YoungDiagram.signRat, Perm.sign_swap hl]

include hq in
/-- Character identity on arbitrary words in adjacent generators. -/
theorem trace_yrep_eq_character {n : ℕ} (hμ : μ.card = n) (w : List (Fin (n - 1))) :
    LinearMap.trace ℚ _ (yrep hg (⟨μ, hμ⟩ : YD n) (w.map (T (q-1) q)).prod) =
      (μ.spechtSubrep ℚ).toRepresentation.character
        ((finCongr hμ.symm).permCongr (w.map fun i => transposition n i.val).prod) := by
  subst n
  obtain ⟨e, he⟩ := exists_polytabloidEquiv hq hg μ
  let g := (w.map fun i => transposition N i.val).prod
  let x := (w.map (T (q-1) q)).prod
  have hx : θ x = of ℚ _ g := by
    unfold x g
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => toPermAlgebra_T _ _ _ _ i)
  have hconj : e.conj ((μ.spechtSubrep ℚ).toRepresentation g) = Y x := by
    refine LinearMap.ext fun y => ?_
    change e ((μ.spechtSubrep ℚ).toRepresentation g (e.symm y)) = _
    rw [he, ← hx, AlgEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  change LinearMap.trace ℚ _ (Y x) = _
  rw [← hconj, LinearMap.trace_conj']
  rfl

end CatLib.HeckeAlgebra.Seminormal
