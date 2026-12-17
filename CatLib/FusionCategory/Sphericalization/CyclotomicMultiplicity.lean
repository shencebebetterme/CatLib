/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:36:29 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BrauerDescent
public import CatLib.FusionRing.MultiplicityOne

/-! # Cyclotomic descent for multiplicity-one restrictions

One common eigenspace of dimension one suffices, even when the
operators do not commute. A finite order element with a simple
eigenvalue is a useful special case. These statements do not use
the Brauer theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCategory
open CategoryTheory Module
open scoped IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category.{0} C] [FusionCategory k C]
    {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (ρ : GrothendieckRing C →+* Module.End L V)
    (irr : ∀ W : Submodule L V, (∀ a : GrothendieckRing C, ∀ v ∈ W, ρ a v ∈ W) →
      W = ⊥ ∨ W = ⊤)

include irr

/-- A one-dimensional character in the restriction, of multiplicity one. -/
theorem cyclotomic_basis_of_eigenspace {ι : Type*} (a : ι → GrothendieckRing C) (e : ι → L)
    (he : ∀ i, e i ∈ cyclotomicUnion L)
    (one : finrank L (⨅ i, Module.End.eigenspace (ρ (a i)) (e i) : Submodule L V) = 1) :
    ∃ d : ℕ, ∃ u : L, 0 < d ∧ IsPrimitiveRoot u d ∧
      ∃ b : Basis (Fin (finrank L V)) L V,
        ∀ a i j, LinearMap.toMatrix b b (ρ a) i j ∈ ℚ⟮u⟯ := by
  obtain ⟨v,f,hv,hf,h⟩ := ActionSpan.rank_one_of_eigenspace ρ (cyclotomicUnion L)
    (traces_in_cyclotomicUnion k ρ) irr a e he one
  obtain ⟨z,hz,w⟩ := cyclotomicUnion.span h
  obtain ⟨n,hn,r⟩ := hz.exists_pow_eq_one
  exact cyclotomic_basis_of_rank_one k ρ irr hv hf hn r w

/-- The criterion applies to a finite order element without an
additional cyclotomicity assumption on its eigenvalue. -/
theorem cyclotomic_basis_of_finite_order (a : GrothendieckRing C)
    (ha : IsOfFinOrder a) (z : L)
    (one : finrank L (Module.End.eigenspace (ρ a) z) = 1) :
    ∃ d : ℕ, ∃ u : L, 0 < d ∧ IsPrimitiveRoot u d ∧
      ∃ b : Basis (Fin (finrank L V)) L V,
        ∀ a i j, LinearMap.toMatrix b b (ρ a) i j ∈ ℚ⟮u⟯ := by
  apply cyclotomic_basis_of_eigenspace k ρ irr (fun _ : Unit => a) (fun _ => z)
  · intro _
    obtain ⟨n,hn,p⟩ := ha.exists_pow_eq_one
    have nz : Module.End.HasEigenvalue (ρ a) z := fun h =>
      Nat.one_ne_zero (one.symm.trans (by
        change Module.End.eigenspace (ρ a) z = ⊥ at h
        rw [h, finrank_bot]))
    have h := nz.pow n
    rw [← map_pow,p,map_one] at h
    obtain ⟨x,hx⟩ := h.exists_hasEigenvector
    have ez : z^n = 1 := by
      apply smul_left_injective L hx.2
      change z ^ n • x = (1:L) • x
      rw [one_smul,← hx.apply_eq_smul, Module.End.one_apply]
    exact cyclotomicUnion.adjoin_le (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,ez⟩)
      (IntermediateField.mem_adjoin_simple_self ℚ z)
  · rw [iInf_const]; exact one

end CatLib.FusionCategory
