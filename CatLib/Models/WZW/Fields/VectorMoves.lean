/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:11:40 +08:00
-/
module

public import CatLib.Models.WZW.Fields.VectorSector
public import CatLib.Models.WZW.Fields.AlcoveGraph

/-! # Detecting branching by the occupied nodes of an affine Dynkin diagram -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open DynkinType Finset Module QuantumGroup.Lusztig WeightModule.Weyl
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {t : DynkinType} {k : ℕ} {J : Type}
local notation "O" => Weight.vacuum t k

open Corner AlcoveGraph

/-- Each occupied finite node provides a distinct move. A second move
at the same node is only needed away from the integral corners. -/
theorem vector_branch (a v : Weight t k) (d : J → Fin t.rank → ℤ)
    (inj : Function.Injective d)
    (edge : ∀ b j, Weight.degree b = a.degree + d j → mult v a b ≠ 0)
    (ne : a ≠ O) (h : t.level a.val < k ∨ a.qdim ≠ 1)
    (f : Fin t.rank → J) (fi : Function.Injective f)
    (p : ∀ i, a.val i ≠ 0 → ∀ l, 0 ≤ a.degree l + d (f i) l)
    (q : ∀ i, a.val i ≠ 0 → t.signedLevel (d (f i)) ≤ 0)
    (aff : J) (apart : ∀ i, f i ≠ aff)
    (pos : ∀ l, 0 ≤ d aff l) (lev : t.signedLevel (d aff) ≤ 1)
    (extra : ∀ i, a.val i ≠ 0 →
      (∃ x : Weight t 1, Integral x ∧ x.val = Pi.single i 1 ∧ t.comark i = 1) ∨
      ∃ j, j ≠ f i ∧ (∀ l, 0 ≤ a.degree l + d j l) ∧ t.signedLevel (d j) ≤ 0) :
    ∃ z, z ≠ O ∧ mult z v v ≠ 0 ∧ mult z a a ≠ 0 := by
  have occ : ∃ i, a.val i ≠ 0 := by
    by_contra! e
    exact ne (Subtype.ext (funext e))
  obtain ⟨i,hi⟩ := occ
  have branch (j : J) (u : j ≠ f i)
      (r : ∀ l, 0 ≤ a.degree l + d j l)
      (w : t.signedLevel (d j) ≤ (k : ℤ) - t.level a.val) :
      ∃ z, z ≠ O ∧ mult z v v ≠ 0 ∧ mult z a a ≠ 0 := by
    obtain ⟨b,hb⟩ := move a (d (f i)) (by
      intro l
      cases l using Fin.cases
      · have := q i hi
        have := a.property
        simp only [coords,extend,Fin.cases_zero]
        omega
      simpa [extend] using p i hi _)
    obtain ⟨c,hc⟩ := move a (d j) (by
      intro l
      cases l using Fin.cases
      · simp only [coords,extend,Fin.cases_zero]
        omega
      simpa [extend] using r _)
    have bc : c ≠ b := fun e => u (inj (add_left_cancel
      (hc.symm.trans ((congrArg Weight.degree e).trans hb))))
    exact common_diagonal bc (edge c j hc) (edge b _ hb)
  by_cases low : t.level a.val < k
  · exact branch aff (apart i).symm (fun l => add_nonneg (Int.natCast_nonneg _) (pos l))
      (by omega)
  have top := le_antisymm a.property (le_of_not_gt low)
  by_cases two : ∃ l, l ≠ i ∧ a.val l ≠ 0
  · obtain ⟨l,u,r⟩ := two
    exact branch _ (fi.ne u) (p l r) (by simpa [top] using q l r)
  push Not at two
  rcases extra i hi with ⟨x,e,r,w⟩|⟨j,u,r,w⟩
  · have m : a.val i = k := by
      apply Eq.trans _ top
      rw [level,sum_eq_single i,w]
      · simp
      · exact fun l _ lne => by simp [two l lne]
      · simp
    have eq : a = along x k := by
      apply Subtype.ext
      funext l
      by_cases le : l = i
      · simp [along,r,le,m]
      simp [along,r,le,two l le]
    exact ((h.resolve_left low) (eq ▸ Corner.qdim e)).elim
  exact branch _ u r (by simpa [top] using w)

end CatLib.WZW
