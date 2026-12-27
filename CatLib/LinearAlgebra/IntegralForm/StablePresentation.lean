/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.IntegralForm.StableDiagonal
public import CatLib.LinearAlgebra.IntegralForm.StableEquivalence
public import CatLib.LinearAlgebra.IntegralForm.LinkingPairing
public import CatLib.LinearAlgebra.IntegralForm.BlockCongruence

/-! # Stable congruence from a torsion pairing and a free rank

Split off the kernel in both integral presentations. An isometry of the
torsion pairings gives congruence after adjoining unimodular blocks.
Stable integral diagonalization replaces both blocks by signed lines.
-/

@[expose] public section
namespace Matrix
open CatLib.IntegralForm
open scoped Matrix

variable {ι κ μ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}

local notation:80 A " ⊞ " B:80 => Matrix.fromBlocks A 0 0 B

/-- A unimodular stabilization can always be replaced by a diagonal stabilization
by entries of absolute value one. -/
theorem Congruent.stabilize_by_units {U : Matrix μ μ ℤ} {W : Matrix ν ν ℤ}
    (h : Congruent (A ⊞ U) (B ⊞ W)) (hU : U.IsSymm) (hW : W.IsSymm)
    (hu : IsUnit U.det) (hw : IsUnit W.det) :
    ∃ (m n : ℕ) (a : Fin m → ℤ) (b : Fin n → ℤ), (∀ i, IsUnit (a i)) ∧
      (∀ j, IsUnit (b j)) ∧ Congruent (A ⊞ diagonal a) (B ⊞ diagonal b) := by
  obtain ⟨l, e, g, P, he, hg, hp, hP⟩ := exists_stable_diagonal_of_unimodular hU hu
  obtain ⟨r, f, t, Q, hf, ht, hq, hQ⟩ := exists_stable_diagonal_of_unimodular hW hw
  have left : Congruent ((A ⊞ U) ⊞ diagonal e) (A ⊞ diagonal g) :=
    (Congruent.blocks_assoc A U _).trans ((Congruent.refl A).fromBlocks
      (hP ▸ Congruent.of_isUnit_det _ hp))
  have right : Congruent ((B ⊞ W) ⊞ diagonal f) (B ⊞ diagonal t) :=
    (Congruent.blocks_assoc B W _).trans ((Congruent.refl B).fromBlocks
      (hQ ▸ Congruent.of_isUnit_det _ hq))
  have hc : Congruent (A ⊞ diagonal (Sum.elim g f)) (B ⊞ diagonal (Sum.elim t e)) := by
    rw [← fromBlocks_diagonal, ← fromBlocks_diagonal]
    exact (Congruent.blocks_assoc _ _ _).symm.trans <|
      (left.symm.fromBlocks (.refl _)).trans <|
      ((h.fromBlocks (.refl _)).fromBlocks (.refl _)).trans <|
      (Congruent.blocks_swap _ _ _).trans <|
      (right.fromBlocks (.refl _)).trans (Congruent.blocks_assoc _ _ _)
  let a := (Fintype.equivFin ((μ ⊕ Fin l) ⊕ Fin r)).symm
  let b := (Fintype.equivFin ((ν ⊕ Fin r) ⊕ Fin l)).symm
  refine ⟨_, _, Sum.elim g f ∘ a, Sum.elim t e ∘ b, ?_, ?_, ?_⟩
  · intro i
    cases h : a i with
    | inl j => simpa [h] using hg j
    | inr j => simpa [h] using hf j
  · intro i
    cases h : b i with
    | inl j => simpa [h] using ht j
    | inr j => simpa [h] using he j
  · exact ((Congruent.refl A).fromBlocks (Congruent.diagonal_equiv _ a).symm).trans
      (hc.trans ((Congruent.refl B).fromBlocks (Congruent.diagonal_equiv _ b)))

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {φ : (ι → ℤ) →+ G} {ψ : (κ → ℤ) →+ H}
    {l : AddCommGroup.torsion G →+ AddCommGroup.torsion G →+ AddCircle (1 : ℚ)}
    {l' : AddCommGroup.torsion H →+ AddCommGroup.torsion H →+ AddCircle (1 : ℚ)}

/-- Equal free ranks and isometric torsion pairings suffice for stable congruence. -/
theorem PresentsLinkingPairing.stable_congruence (hA : A.IsSymm) (hB : B.IsSymm)
    (hφ : A.Presents φ) (hψ : B.Presents ψ)
    (hl : A.PresentsLinkingPairing φ l) (hl' : B.PresentsLinkingPairing ψ l')
    (hr : Module.finrank ℤ G = Module.finrank ℤ H)
    (F : AddCommGroup.torsion G ≃+ AddCommGroup.torsion H)
    (hF : ∀ a b, l' (F a) (F b) = l a b) :
    ∃ (m n : ℕ) (a : Fin m → ℤ) (b : Fin n → ℤ), (∀ i, IsUnit (a i)) ∧
      (∀ j, IsUnit (b j)) ∧ Congruent (A ⊞ diagonal a) (B ⊞ diagonal b) := by
  obtain ⟨m, D, hD, hd, hc, e, he⟩ := hl.decompose hA hφ
  obtain ⟨n, D', hD', hd', hc', e', he'⟩ := hl'.decompose hB hψ
  let f := (e.trans F).trans e'.symm
  obtain ⟨U, W, hU, hW, hu, hw, h⟩ := exists_unimodular_congruent_of_isometry
    hD hD' hd hd' f fun x y x' y' hx hy => by
      have eq := hF (e (Submodule.Quotient.mk x)) (e (Submodule.Quotient.mk y))
      rw [show F (e (Submodule.Quotient.mk x)) = e' (Submodule.Quotient.mk x') from
        (e'.apply_symm_apply _).symm.trans (congrArg e' hx),
        show F (e (Submodule.Quotient.mk y)) = e' (Submodule.Quotient.mk y') from
        (e'.apply_symm_apply _).symm.trans (congrArg e' hy), he, he', AddCircle.coe_neg,
        AddCircle.coe_neg, neg_inj, eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub,
        AddCircle.coe_eq_zero_iff] at eq
      obtain ⟨z, hz⟩ := eq
      exact ⟨z, by rw [← hz, zsmul_one]⟩
  rw [hr] at hc
  have h' : Congruent (A ⊞ U) (B ⊞ W) :=
    (hc.fromBlocks (.refl U)).trans <| (Congruent.blocks_swap _ _ _).trans <|
    (h.fromBlocks (.refl _)).trans <| (Congruent.blocks_swap _ _ _).trans
      (hc'.symm.fromBlocks (.refl W))
  exact h'.stabilize_by_units hU hW hu hw

end Matrix
