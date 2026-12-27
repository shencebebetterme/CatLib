/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R578.
-/
module

public import CatLib.CategoryTheory.GroupoidCardinality
public import CatLib.Topology.Covering.Holonomy
public import CatLib.Topology.Covering.FiniteGeneration

@[expose] public section

/-! # The untwisted finite gauge partition function

For a connected base the partition function is computed using the holonomy classification
of principal bundles and the orbit formula for groupoid cardinality. Compact manifolds have
finitely generated fundamental group, so this also gives the finite sums in Freed–Quinn (5.14).
-/

universe u v

namespace CatLib.FiniteGauge

open CategoryTheory

/-- The partition function of the untwisted gauge theory with group `Γ` on the space `X`: the
sum, over the isomorphism classes of principal `Γ`-bundles `P` over `X`, of `1 / #Aut P`, where
`Aut P` is the group of automorphisms of `P` over the identity of `X`.  A bundle with
infinitely many automorphisms contributes `0`, and the sum is `0` when infinitely many classes
contribute a non-zero number; neither happens for a finite group `Γ` and a compact manifold `X`.

See more: freed-quinn-finite-gauge-group p.11 ; freed-quinn-finite-gauge-group p.9
Convention: a rational number, defined for every group and space; outside the source's domain of finite groups and compact manifolds a bundle with infinitely many automorphisms counts 0, and the sum is 0 when infinitely many classes count a non-zero number. -/
noncomputable def partitionFunction (Γ : Type v) [Group Γ] (X : Type u) [TopologicalSpace X] : ℚ :=
  groupoidCardinality (PrincipalBundle Γ X)

variable {Γ : Type v} [Group Γ] [Finite Γ] {X : Type u} [TopologicalSpace X]

section Count

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- The holonomy count is valid for any such base, even if its fundamental group is
not finitely generated. -/
theorem partitionFunction_eq_card_div_card (hX : SemilocallySimplyConnected X) (x : X) :
    partitionFunction Γ X =
      (Nat.card (FundamentalGroup X x →* Γ) : ℚ) / (Nat.card Γ : ℚ) := by
  let _ := MonoidHom.conjMulAction (FundamentalGroup X x) Γ
  let pt : ∀ P : PrincipalBundle Γ X, P.proj ⁻¹' {x} := fun P => (P.nonempty_fiber x).some
  refine groupoidCardinality_eq_of_orbitEquiv
    (PrincipalBundle.isoClassEquivConjClass hX x) (fun P => P.holonomy (pt P))
    (fun P => PrincipalBundle.isoClassEquivConjClass_mk hX x P (pt P)) fun P => ?_
  rw [MonoidHom.stabilizer_conjMulAction, P.card_aut (pt P)]

/-- One may choose an arbitrary conjugacy transversal. -/
theorem partitionFunction_eq_finsum_mem (hX : SemilocallySimplyConnected X) (x : X)
    (s : Set (FundamentalGroup X x →* Γ))
    (hs : ∀ β : FundamentalGroup X x →* Γ, ∃! r, r ∈ s ∧ ∃ g : Γ, ∀ γ, r γ = g * β γ * g⁻¹) :
    partitionFunction Γ X =
      ∑ᶠ β ∈ s, (1 : ℚ) / (Nat.card (Subgroup.centralizer (Set.range β)) : ℚ) := by
  rw [partitionFunction_eq_card_div_card hX x]
  exact (MonoidHom.finsum_mem_inv_card_centralizer ℚ s hs).symm

end Count

/-- Freed–Quinn (5.14) on a compact connected manifold modelled on a real normed space.
The count includes the finite generation input, the centralizer and full holonomy sums,
and the normalized number of homomorphisms. -/
theorem partitionFunction_charted (Γ : Type v) [Group Γ] [Finite Γ]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type u) [TopologicalSpace X]
    [ChartedSpace E X] [ConnectedSpace X] [CompactSpace X] [R1Space X] (x : X) :
    Finite (FundamentalGroup X x →* Γ) ∧
      (∀ s : Set (FundamentalGroup X x →* Γ),
        (∀ β : FundamentalGroup X x →* Γ, ∃! r, r ∈ s ∧ ∃ g : Γ, ∀ γ, r γ = g * β γ * g⁻¹) →
          partitionFunction Γ X =
              ∑ᶠ r ∈ s, 1 / (Nat.card (Subgroup.centralizer (Set.range r)) : ℚ) ∧
            ∑ᶠ r ∈ s, 1 / (Nat.card (Subgroup.centralizer (Set.range r)) : ℚ) =
              ∑ᶠ β : FundamentalGroup X x →* Γ,
                1 / ((Nat.card (Subgroup.centralizer (Set.range β)) : ℚ) *
                  (Nat.card {β' : FundamentalGroup X x →* Γ //
                    ∃ g : Γ, ∀ γ, β' γ = g * β γ * g⁻¹} : ℚ))) ∧
      ∑ᶠ β : FundamentalGroup X x →* Γ,
          1 / ((Nat.card (Subgroup.centralizer (Set.range β)) : ℚ) *
            (Nat.card {β' : FundamentalGroup X x →* Γ //
              ∃ g : Γ, ∀ γ, β' γ = g * β γ * g⁻¹} : ℚ)) =
        1 / (Nat.card Γ : ℚ) * (Nat.card (FundamentalGroup X x →* Γ) : ℚ) ∧
      partitionFunction Γ X * (Nat.card Γ : ℚ) =
        (Nat.card (FundamentalGroup X x →* Γ) : ℚ) := by
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace E X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hS : SemilocallySimplyConnected X :=
    ChartedSpace.semilocallySimplyConnected E X
  have hcount := partitionFunction_eq_card_div_card (Γ := Γ) hS x
  have hall := MonoidHom.finsum_inv_card_centralizer_mul_card_conj
    (P := FundamentalGroup X x) (G := Γ) ℚ
  have hΓ : (Nat.card Γ : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Γ)).ne'
  refine ⟨ChartedSpace.finite_monoidHom_fundamentalGroup E X x Γ,
    fun s hs => ?_, ?_, ?_⟩
  · have hsum := partitionFunction_eq_finsum_mem hS x s hs
    exact ⟨hsum, by rw [← hsum, hcount, hall]⟩
  · rw [hall]
    field_simp
  · rw [hcount]
    field_simp

end CatLib.FiniteGauge
