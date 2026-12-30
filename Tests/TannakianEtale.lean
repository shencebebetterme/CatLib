/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:11:22 +08:00
-/
import CatLib.Models.FiniteGroupRepresentations.EtaleOrbits

/-! # Tannakian condensation, embeddings and changes of presentation -/

noncomputable section
open CatLib CategoryTheory CatLib.FiniteGroupRepresentations CatLib.CondensableAlgebraClass
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false

variable {k G : Type} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] (H K : Subgroup G)

example : cosetClass k H ≤ cosetClass k K ↔ ∃ g : ConjAct G, K ≤ g • H :=
  cosetClass_le_iff k H K

example : cosetClass k H = cosetClass k K ↔ ∃ g : ConjAct G, g • K = H :=
  cosetClass_eq_iff k H K

example : fpDim (cosetClass k H) = H.index := fpDim_cosetClass k H

example : LinearBraidedEquivalence k (LocalModules (cosetAlgebra k G H).X) (FDRep k H) :=
  cosetCondensation k H

example : cosetClass k K ∈ MulAction.orbit (BraidedAutEquivClass k (FDRep k G))
    (cosetClass k H) ↔ ∃ e : MulAut G, e • H = K :=
  mem_coset_orbit_iff k H K

variable {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (E : LinearBraidedEquivalence k C (FDRep k G))

example : CondensableAlgebraClass k C ≃o (SubgroupConjugacyClass G)ᵒᵈ :=
  E.subgroupClasses

example : MulAction.orbitRel.Quotient (BraidedAutEquivClass k C) (CondensableAlgebraClass k C) ≃
    SubgroupOrbit (MulAut G) G :=
  E.subgroupOrbits

example {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A)
    (h : E.subgroupClasses (of ha) = OrderDual.toDual (SubgroupOrbit.mk (ConjAct G) H)) :
    letI := ha.1.1
    fusionFPDim k A = H.index ∧
      Nonempty (LinearBraidedEquivalence k (LocalModules A) (FDRep k H)) :=
  ⟨E.subgroup_index ha H h,E.subgroup_condensation ha H h⟩
