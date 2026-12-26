/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:35:03 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModularDataFiber
public import CatLib.Modular.MignardSchauenburg

/-! # Finite but unbounded multiplicity of modular data

The rank-49 example gives failure of injectivity. The larger families lie
in single fibers of the modular-data map. Their ranks need not be equal as
the size of the family varies.
-/

@[expose] public section
noncomputable section
namespace CatLib.MignardSchauenburg
open CategoryTheory TwistedDouble ModularRankModel.Positive
open scoped Classical
attribute [local instance] braidedFusionRep
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ} {r : ℕ}

/-- Regard a double of the given rank as a positive modular model. -/
def model (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (p : Nat.card (SimpleClass (Rep h n)) = r) : ModularRankModel.Positive.{1} r := by
  let := SimpleClass.fintype ℂ (Rep h n)
  let := PremodularCategory.ofRibbon ℂ (repRibbon h n)
  let := ModularFusionCategory.ofModular ℂ (repRibbon_modular h n)
  let num := (Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card).symm.trans p)).symm
  exact ⟨{ carrier := Rep h n, numbering := num }, repRibbon_positive h n⟩

/-- Already at rank 49, S and T fail to distinguish positive modular
categories up to braided equivalence. -/
theorem not_injective_rank49 : ¬ Function.Injective (modularData.{1} (n := 49)) := by
  obtain ⟨φ, _, _, ft, ω, η, h, n, t, m, r, s, ⟨e⟩, ne⟩ := exists_order55
  intro inj
  have same : modularData (classOf (model h n r)) = modularData (classOf (model t m s)) :=
    modularData_eq.mpr ⟨e.rep h n t m⟩
  exact ne (classOf_eq.mp (inj same))

/-- There is no uniform upper bound on the number of braided equivalence
classes in a fiber, even for positive modular categories. -/
theorem unbounded_fibers (d : ℕ) :
    ∃ (r : ℕ) (x : Data.{1} r), d < Nat.card (Fiber x) := by
  obtain ⟨G, _, _, ω, h, n, eq, ne⟩ := exists_family (d + 1)
  let r := Nat.card (SimpleClass (Rep (h 0) (n 0)))
  let e (i : Fin (d + 1)) := (eq i 0).some.rep (h i) (n i) (h 0) (n 0)
  have card (i) : Nat.card (SimpleClass (Rep (h i) (n i))) = r :=
    Nat.card_congr (e i).labels
  let X (i) := model (h i) (n i) (card i)
  let x := modularData (classOf (X 0))
  let f (i : Fin (d + 1)) : Fiber x := ⟨classOf (X i), modularData_eq.mpr ⟨e i⟩⟩
  have inject : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact ne i j hne (classOf_eq.mp (show classOf (X i) = classOf (X j) from
      congrArg Subtype.val hij))
  let := finite_fiber x
  have size := Nat.card_le_card_of_injective f inject
  rw [Nat.card_fin] at size
  exact ⟨r, x, Nat.lt_of_succ_le size⟩

end CatLib.MignardSchauenburg
