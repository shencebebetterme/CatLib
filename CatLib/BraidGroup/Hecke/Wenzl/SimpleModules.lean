/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Wenzl.Quotient

@[expose] public section
/-! # Simple modules of the reduced Hecke tower

The simple modules are the path spaces of the alcove diagrams. Each occurs
once in the list of simple modules up to isomorphism. The restriction to
one strand fewer is described by `exists_restriction`. -/

namespace CatLib.HeckeAlgebra.Wenzl

open scoped Matrix

variable {k l K n : ℕ}

/-- Equivalently, the Markov trace may be specified on the braid generators. -/
theorem limitTrace_iff_generators [NeZero l] (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    (tr : Limit ℂ (root l-1) (root l) →ₗ[ℂ] ℂ) :
    (tr 1 = 1 ∧ (∀ x y, tr (x*y) = tr (y*x)) ∧
      ∀ (m : ℕ) (x : HeckeAlgebra ℂ (root l-1) (root l) (m+1)),
        tr (toLimit _ _ (m+1) x * toLimit _ _ (m+2) (T _ _ (Fin.last m))) =
          root l ^ k * (1 - root l) / (1 - root l ^ k) * tr (toLimit _ _ (m+1) x)) ↔
      tr = limitTrace hl hk hkl := by
  rw [← limitTrace_iff hl hk hkl, isMarkovTrace_and_apply_idem_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine forall_congr' fun m => forall_congr' fun x => ?_
  have hz : root l ^ k * (1 - root l) / (1 - root l ^ k) = markovParam l k := by
    rw [markovParam, ← neg_sub (1 : ℂ) (root l ^ k), ← neg_sub (1 : ℂ) (root l),
      mul_neg, neg_div_neg_eq]
  rw [hz, idem, map_smul, map_sub, map_smul, map_one, mul_smul_comm, mul_sub, mul_smul_comm,
    mul_one, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ (one_add_root_ne_zero hl), markovParam_eq hl hk hkl, eta]
  constructor <;> intro h <;> linear_combination -h

variable [NeZero (k+K)] (hl : 3 ≤ k+K) (hk : 2 ≤ k) (hK : 0 < K)

/-- The path space of each admissible endpoint as a module over the reduced algebra. -/
abbrev Simple (μ : Alc k (k+K) n) :=
  LabelModule hk (blockHom_surjective hl hk hK) (blockHom_eq_zero_iff hl hk) μ

theorem simple_isSimpleModule (μ : Alc k (k+K) n) :
    IsSimpleModule (Reduced k K n) (Simple hl hk hK μ) := by
  have := nonempty_fiber hk hK μ
  have : Nonempty (Fin (Fintype.card (Fiber μ))) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  have : Nontrivial (Simple hl hk hK μ) :=
    inferInstanceAs (Nontrivial (Fin (Fintype.card (Fiber μ)) → ℂ))
  exact SimpleFamily.isSimpleModule_of_surjective
    (action_bijective hk (blockHom_surjective hl hk hK) (blockHom_eq_zero_iff hl hk) hK).2 μ

/-- The alcove diagrams classify the simple modules of the reduced algebras. -/
theorem existsUnique_simple (V : Type*) [AddCommGroup V] [Module (Reduced k K n) V]
    [IsSimpleModule (Reduced k K n) V] :
    ∃! μ : Alc k (k+K) n, Nonempty (Simple hl hk hK μ ≃ₗ[Reduced k K n] V) := by
  obtain ⟨μ, ⟨e⟩⟩ := exists_labelModule_equiv (n := n) hk (blockHom_surjective hl hk hK)
    (blockHom_eq_zero_iff hl hk) hK V
  refine ⟨μ, ⟨e⟩, fun ν ⟨f⟩ => ?_⟩
  have := simple_isSimpleModule hl hk hK ν
  have := IsSimpleModule.nontrivial (Reduced k K n) (Simple hl hk hK ν)
  by_contra h
  exact (SimpleFamily.isEmpty_linearEquiv_of_surjective
    (action_bijective hk (blockHom_surjective hl hk hK) (blockHom_eq_zero_iff hl hk) hK).2 h).false
      (f.trans e.symm)

include hk in
/-- The single-row label exists up to the level bound and gives the trivial Hecke action. -/
theorem exists_row (hn : n ≤ K) :
    ∃ μ : Alc k (k+K) n, μ.1.rowLen 0 = n ∧
      ∀ i : Fin (n-1), finRep hl μ (T _ _ i) = root (k+K) • 1 := by
  let ν := YoungDiagram.ofRowLens [n] (by simp; decide)
  have hr : ν.rowLen 0 = n := YoungDiagram.rowLen_ofRowLens (w := [n]) (hw := by simp; decide) ⟨0, by simp⟩
  have hc : ν.colLen 0 ≤ 1 := by
    rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen]
    simp [ν, YoungDiagram.mem_ofRowLens]
  have hn' : ν.card = n := by
    simpa [hr] using (YoungDiagram.sum_rowLen hc).symm
  exact ⟨⟨ν, hn', by omega, by omega⟩, hr, finRep_T_of_row hk _ hc⟩

end CatLib.HeckeAlgebra.Wenzl
