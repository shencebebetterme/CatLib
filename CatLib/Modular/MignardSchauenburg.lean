/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:33:20 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleData
public import Mathlib.GroupTheory.SemidirectProduct
import CatLib.QuantumTopology.TwistedCenter
import CatLib.Modular.MignardSchauenburg.Families.Theorems

/-! # Modular categories are not determined by their modular data

We use the matrix-center calculations of quantum-topology R1102–1103
(revision 4934c65). The models in the statements are CatLib's right
representations of twisted doubles. Their S and T entries are the projective
character formulas of `TwistedDouble.labelS` and `TwistedDouble.labelT`.

Reference: Mignard and Schauenburg, *Modular categories are not determined
by their modular data*, 2017, arXiv:1708.02796.
-/

@[expose] public section
noncomputable section
namespace CatLib.MignardSchauenburg
open CategoryTheory TwistedDouble
open scoped Classical SemidirectProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "C₅" => Multiplicative (ZMod 5)
local notation "C₁₁" => Multiplicative (ZMod 11)

/-- The group of order 55 with action by 3 gives two rank-49 twisted
doubles with identical modular data and no linear braided equivalence. -/
theorem exists_order55 :
    ∃ φ : C₅ →* MulAut C₁₁,
      (∀ a : ZMod 11, φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd a) =
        Multiplicative.ofAdd (3 * a)) ∧
      Nat.card (C₁₁ ⋊[φ] C₅) = 55 ∧
      ∃ (_ : Fintype (C₁₁ ⋊[φ] C₅))
        (ω η : (C₁₁ ⋊[φ] C₅) → (C₁₁ ⋊[φ] C₅) → (C₁₁ ⋊[φ] C₅) → ℂˣ)
        (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
        (t : IsAssociatorCocycle η) (m : IsNormalizedAssociator η),
        Nat.card (SimpleClass (Rep h n)) = 49 ∧ Nat.card (SimpleClass (Rep t m)) = 49 ∧
        Nonempty (LabelDataEquiv ω η) ∧
        ¬ Nonempty (LinearBraidedEquivalence ℂ (Rep h n) (Rep t m)) := by
  obtain ⟨φ, hφ, ft, ω, η, a, b, ⟨r, s⟩, same, ne⟩ :=
    CatLib.TensorCategory.MignardSchauenburg.exists_cocycles_order55
  have n := QuantumTopology.normalized (ω := ω) a
  have m := QuantumTopology.normalized (ω := η) b
  refine ⟨φ, hφ, ?_, ft, ω.val, η.val, QuantumTopology.cocycle ω, n,
    QuantumTopology.cocycle η, m, (QuantumTopology.TwistedCenter.rank n).trans r,
    (QuantumTopology.TwistedCenter.rank m).trans s,
    QuantumTopology.TwistedCenter.same n m same,
    QuantumTopology.TwistedCenter.inequivalent n m ne⟩
  rw [SemidirectProduct.card]
  change Nat.card (ZMod 11) * Nat.card (ZMod 5) = 55
  simp only [Nat.card_eq_fintype_card, ZMod.card]

/-- A single finite group and a family of normalized cocycles give any
prescribed number of pairwise inequivalent twisted doubles sharing S and T. -/
theorem exists_family (d : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (ω : Fin d → G → G → G → ℂˣ) (h : ∀ i, IsAssociatorCocycle (ω i))
      (n : ∀ i, IsNormalizedAssociator (ω i)),
      (∀ i j, Nonempty (LabelDataEquiv (ω i) (ω j))) ∧
      ∀ i j, i ≠ j → ¬ Nonempty
        (LinearBraidedEquivalence ℂ (Rep (h i) (n i)) (Rep (h j) (n j))) := by
  obtain ⟨p, _, G, _, _, π, same, ne⟩ := CatLib.TensorCategory.exists_inflated_family d
  let := Fintype.ofFinite G
  let w (i : Fin d) := CatLib.TensorCategory.MignardSchauenburg.inflCocycle π ((i.val + 1) ^ 2)
  have n (i) : IsNormalizedAssociator (w i).val :=
    QuantumTopology.normalized (ω := w i)
      (CatLib.TensorCategory.MignardSchauenburg.isNormalizedMulCocycle₃_inflCocycle π _)
  exact ⟨G, inferInstance, inferInstance, fun i => (w i).val,
    fun i => QuantumTopology.cocycle (w i), n,
    fun i j => QuantumTopology.TwistedCenter.same (n i) (n j) (same i j),
    fun i j hij => QuantumTopology.TwistedCenter.inequivalent (n i) (n j) (ne i j hij)⟩

end CatLib.MignardSchauenburg
