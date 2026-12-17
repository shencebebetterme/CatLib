/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:16:38 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairSpherical
public import CatLib.Classification.RankFour.DualPairFamilies
public import CatLib.Classification.RankFour.NearGroupBound
public import CatLib.Classification.RankFour.SFamilyClassification

/-! # Rank four with one nontrivial dual pair

With the unit and the dual pair specified, the multiplication table
itself lies on a six-element list. The spherical structure needed for
the parameter bounds follows from the existence of the dual pair.

See Larson, *Pseudo-unitary non-self-dual fusion categories of rank 4*,
Theorem 1.1, and Siehler, *Near-group categories*, Theorem 1.1.
-/

@[expose] public section
namespace CatLib.RankFour
open CategoryTheory
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (e : Fin 4 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (e i) = e (pairDual i))

include unit dual

/-- In the numbering `(𝟙, Y, X, Xᘁ)`, the multiplication of the actual
simples is one of four near-group tables or two involution tables. -/
theorem dualPair_tables :
    (∃ m ∈ [0,2,3,6], categoryTable ℂ e = nearGroupC3 m) ∨
    (∃ m ∈ [0,1], categoryTable ℂ e = involutionFamily m) := by
  obtain ⟨p,hs⟩ := spherical_of_dualPair_numbering e unit dual
  rcases DualPairCover.two_families e unit dual p hs with ⟨m,t⟩|⟨m,t⟩
  · exact Or.inl ⟨m,by simpa using nearGroup_parameter e unit dual m t p hs,t⟩
  · have le := SFamily.parameter_le_one e unit dual p hs t
    exact Or.inr ⟨m,by simp; omega,t⟩

/-- For a near-group realization with three invertibles and positive
multiplicity `m`, the order bound `3 ≤ m + 1` is strict exactly when
`3 ∣ m`. Equality forces the representation table of `A₄`. -/
theorem nearGroupC3_order_control {m : ℕ} (t : categoryTable ℂ e = nearGroupC3 m)
    (pos : 0 < m) :
    3 ≤ m + 1 ∧ (3 < m + 1 ↔ 3 ∣ m) ∧ (3 = m + 1 → categoryTable ℂ e = Model.repA4.table) := by
  obtain ⟨p,hs⟩ := spherical_of_dualPair_numbering e unit dual
  have h := nearGroup_parameter e unit dual m t p hs
  refine ⟨by omega,by omega,fun eq => ?_⟩
  have hm : m = 2 := by omega
  subst m
  exact t

end CatLib.RankFour
