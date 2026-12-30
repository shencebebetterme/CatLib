/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The graded-dual bound adapts quantum-topology cc485809, R1537, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Cohomology.SkewFamily.Cartan
public import CatLib.HopfAlgebra.SkewFamily.Graded.Dual
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Cohomology from root presentations of pointed Hopf algebras

A maximal family gives an upper bound on the dimension by passing to the
associated graded of the dual. The skew family there has transposed braiding,
so the two products of root orders agree. A root presentation of the original
family then computes cohomology without any generation hypothesis.
-/

@[expose] public section
noncomputable section

universe u

namespace CatLib.HopfCohomology

open Pointed

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Ring H]
  [HopfAlgebra k H] [FiniteDimensional k H]

/-- Root presentations for a maximal skew family and its transposed braiding
suffice for finite generation. -/
theorem of_isMaximal_of_rootPresentations
    {Γ : Type*} [CommGroup Γ] [Fintype Γ] {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : SkewFamily k H Γ ι} (hp : IsPointedCoalgebra k H) (hF : F.IsMaximal)
    (hG : ∀ g, IsGroupLikeElem k g → g ∈ Set.range F.group) {T : CartanTypeDatum F.braiding}
    (P : SkewFamily.RootPresentation T)
    (hP' : ∀ (A : Type u) [Ring A] [Bialgebra k A] [FiniteDimensional k A]
      (F' : SkewFamily k A (Γ →* kˣ) ι), (∀ i j, F'.braiding i j = F.braiding j i) →
      ∀ T' : CartanTypeDatum F'.braiding, Nonempty (SkewFamily.RootPresentation T')) :
    FiniteGeneration k H := by
  classical
  obtain ⟨A, _, _, _, F', hdim, hbr, htop⟩ := hF.exists_gradedDual hp hG
  let := Fintype.ofFinite (Γ →* kˣ)
  have hcard : Nat.card (Γ →* kˣ) = Nat.card Γ :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Γ k
  have hlarge : IsLargeBraiding F'.braiding := by
    obtain ⟨n, hn, hpr, hpow⟩ := T.large
    exact ⟨n, hn, hpr, fun i j => by rw [hbr, hpow]⟩
  obtain ⟨T', -, hT'⟩ := T.exists_of_hasSameDiagram hlarge
    ⟨fun i => hbr i i, fun i j => by rw [hbr, hbr, mul_comm]⟩
  obtain ⟨P'⟩ := hP' A F' hbr T'
  have hgen : F'.generatedSpan = ⊤ := by
    refine eq_top_iff.2 (le_trans ?_ P'.adjoin_le_generatedSpan)
    rw [htop, Algebra.top_toSubmodule]
  have hupper := P'.finrank_generatedSpan
  rw [hgen, finrank_top, hdim, hT', ← Nat.card_eq_fintype_card, hcard,
    Nat.card_eq_fintype_card] at hupper
  exact P.finiteGeneration_of_finrank_le hupper.le

/-- Reduction for finite-dimensional pointed Hopf algebras over abelian
groups of order prime to every prime below eleven. -/
theorem of_pointed_of_rootPresentations (hp : IsPointedCoalgebra k H)
    (hc : ∀ g h : GroupLike k H, g * h = h * g)
    (horder : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card (GroupLike k H))
    (hP : ∀ {m : ℕ} {A Γ : Type u} [Ring A] [Bialgebra k A] [FiniteDimensional k A]
      [CommGroup Γ] [Fintype Γ] (F : SkewFamily k A Γ (Fin m)) (T : CartanTypeDatum F.braiding),
      (∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card Γ) → Nonempty (SkewFamily.RootPresentation T)) :
    FiniteGeneration k H := by
  classical
  let := finite_groupLike k H
  let := Fintype.ofFinite (GroupLike k H)
  let : CommGroup (GroupLike k H) :=
    { (inferInstance : Group (GroupLike k H)) with mul_comm := hc }
  obtain ⟨m, F, -, hFg, hmax, -⟩ := exists_cartan_firstLayer hp hc horder
  let := F.moduleFinite_nullQuotient
  obtain ⟨T⟩ := CartanTypeDatum.nonempty (F.toDatum.isLargeBraiding horder)
  obtain ⟨P⟩ := hP F T horder
  refine of_isMaximal_of_rootPresentations hp hmax (fun g hg => ⟨⟨g, hg⟩, by rw [hFg]; rfl⟩)
    P ?_
  intro A _ _ _ F' _ T'
  let := Fintype.ofFinite (GroupLike k H →* kˣ)
  refine hP F' T' ?_
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  exact horder

end CatLib.HopfCohomology
