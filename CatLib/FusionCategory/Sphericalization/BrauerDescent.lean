/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:33:24 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.CyclotomicDescent
public import CatLib.FusionRing.BrauerRankOne
public import CatLib.FusionRing.CyclotomicUnion

/-! # EGNO 9.3.13 reduced to the Brauer theorem over the cyclotomic extension

Use 9.3.11 for the full character. The algebra over the field of all
cyclotomic numbers is central simple by the trace pairing. A trivial
Brauer class gives a rank-one operator at a finite cyclotomic level,
and hence an orbit basis over a single cyclotomic field.

The number-theoretic input is explicit. In the book it is supplied
by Serre, *Local Fields*, p. 162, using the local-global theorem for
the Brauer group of a number field.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCategory
open CategoryTheory Module
open scoped IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u v
variable {L : Type u} [Field L] [IsAlgClosed L] [CharZero L]
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category.{0} C] [FusionCategory k C]
    {V : Type v} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (ρ : GrothendieckRing C →+* Module.End L V)

theorem traces_in_cyclotomicUnion (a : GrothendieckRing C) :
    LinearMap.trace L V (ρ a) ∈ cyclotomicUnion L := by
  obtain ⟨n,z,hn,p,h⟩ := representation_traces_cyclotomic k ρ
  have le : Algebra.adjoin ℤ ({z} : Set L) ≤ ℚ⟮z⟯.toSubalgebra.restrictScalars ℤ := by
    apply Algebra.adjoin_le
    rintro _ ⟨rfl⟩
    exact IntermediateField.mem_adjoin_simple_self ℚ z
  exact cyclotomicUnion.adjoin_le
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,p.pow_eq_one⟩) (le (h a))

variable [Nontrivial V]
    (irr : ∀ W : Submodule L V, (∀ a : GrothendieckRing C, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤)

include irr in
/-- The only external hypothesis is vanishing of the Brauer group
of the field of all cyclotomic numbers. -/
theorem cyclotomic_basis_of_trivial_brauer
    (split : Subsingleton (BrauerGroup.{u,max u v} (cyclotomicUnion L))) :
    ∃ d : ℕ, ∃ u : L, 0 < d ∧ IsPrimitiveRoot u d ∧
      ∃ b : Basis (Fin (finrank L V)) L V,
        ∀ a i j, LinearMap.toMatrix b b (ρ a) i j ∈ ℚ⟮u⟯ := by
  obtain ⟨v,f,hv,hf,h⟩ := ActionSpan.rank_one_of_trivial_brauer ρ irr (cyclotomicUnion L)
    (traces_in_cyclotomicUnion k ρ) split
  obtain ⟨z,hz,w⟩ := cyclotomicUnion.span h
  obtain ⟨n,hn,e⟩ := hz.exists_pow_eq_one
  exact cyclotomic_basis_of_rank_one k ρ irr hv hf hn e w

end CatLib.FusionCategory
