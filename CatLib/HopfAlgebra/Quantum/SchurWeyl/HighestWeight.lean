/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.SchurWeyl.WeightSpaces
public import CatLib.YoungDiagram.RowLengths

@[expose] public section
/-! # Highest weights in the Schur–Weyl decomposition

Each Schur module contains the weight of the row-reading tableau. The highest
weights are dominant, and uniqueness of simple highest weight modules forces
their labels to form a permutation of the diagrams. Comparing the sums of
their heights then identifies the row-reading weights as highest. -/

noncomputable section
namespace CatLib.QuantumGroup.GL
open CategoryTheory Hopf HeckeAlgebra HeckeAlgebra.Seminormal QuantumSchurWeyl
open HeckeAlgebra.WordOperators
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem exists_diagram {N n : ℕ} (f : Fin n → Fin N) (hf : Antitone (letterCount f)) :
    ∃ μ : Shapes N n, ∀ a : Fin N, μ.1.1.rowLen a = letterCount f a := by
  obtain ⟨μ, hμ, hrow⟩ := YoungDiagram.exists_rowLen_eq _ hf
  refine ⟨⟨⟨μ, ?_⟩, hμ⟩, hrow⟩
  rw [← YoungDiagram.sum_rowLen hμ, Finset.sum_range]
  calc ∑ a : Fin N, μ.rowLen a = ∑ a : Fin N, letterCount f a :=
        Finset.sum_congr rfl fun a _ => hrow a
    _ = n := by
        simp only [letterCount]
        rw [← Finset.card_eq_sum_card_fiberwise fun m _ => Finset.mem_univ (f m),
          Finset.card_univ, Fintype.card_fin]

variable {k : Type*} [Field k] (q : kˣ) {m n : ℕ} (ok : (q:k) ≠ (q:k)⁻¹)
  (hg : IsGeneric ((q:k) * q))
local notation "N" => (m + 1)
local notation "L" => lattice q m ok
local notation "π" => tensorPowerRep (vectorRep q m ok) n

/-- A Schur module contains the weight of its row-reading tableau. -/
theorem schurModule_weight (μ : Shapes N n) :
    ∃ r : Fin n → Fin N, (∀ a, letterCount r a = μ.1.1.rowLen a) ∧
      ∃ l, IsWeightVector q ok (schurSpace q hg μ) r l := by
  obtain ⟨f, x, hf, hm, hn⟩ := exists_weight_vector q hg μ
  refine ⟨f, hf, _, hm, hn, fun a => ?_⟩
  rw [← Module.End.mul_apply, (commute_squareAction q m n ok _ x).eq, Module.End.mul_apply,
    tensorPowerRep_K_word q ok, map_smul]

variable (h : ∀ d : ℕ, 0 < d → (q:k)^d ≠ 1)
include h

/-- The multiplicity space of a Specht module is simple with highest weight the
row lengths of the same Young diagram. -/
theorem schurModule_highest (μ₀ : Shapes N n) :
    IsHighestWeight q ok (fun j => (μ₀.1.1.rowLen j : ℤ)) (schurModule q ok hg μ₀) := by
  classical
  let := Fintype.ofFinite (Shapes N n)
  let W := fun μ : Shapes N n => schurSpace q hg μ
  have hW (μ) : ∀ a, ∀ w ∈ W μ, π a w ∈ W μ :=
    fun a _ hw => mem_schurSpace_of_commute q hg (commute_squareAction q m n ok a) μ hw
  have hhw : ∀ μ f l, IsWeightVector q ok (W μ) f l →
      (∀ i, π ((L).ofRoot (E (Datum.typeA q m ok) i)) l = 0) →
      IsHighestWeight q ok (fun a => (letterCount f a : ℤ)) (schurModule q ok hg μ) := by
    intro μ f l hl hE
    refine ⟨schurModule_irreducible q ok hg h μ, ⟨l, hl.1⟩,
      fun hz => hl.2.1 (congrArg Subtype.val hz), fun i => Subtype.ext (hE i), fun j => ?_⟩
    rw [zpow_natCast]
    exact Subtype.ext (hl.2.2 j)
  choose r₀ hr₀ hweight using fun μ : Shapes N n => schurModule_weight q ok hg μ
  choose f hf hfhw hfmax using fun μ => exists_highest_weight q ok h (hW μ) (hweight μ)
  choose lf hlf hlfE using hfhw
  have htop μ := hhw μ _ _ (hlf μ) (hlfE μ)
  choose σ hσ using fun μ => exists_diagram (f μ) (fun i j hij => by
    exact_mod_cast (htop μ).antitone h hij)
  have hσinj : Function.Injective σ := fun μ ν e => by
    by_contra hne
    have hfun : (fun a => (letterCount (f ν) a : ℤ)) = fun a => (letterCount (f μ) a : ℤ) :=
      funext fun a => by rw [← hσ, ← hσ, e]
    have hν := htop ν
    rw [hfun] at hν
    obtain ⟨e'⟩ := IsHighestWeight.nonempty_iso h (htop μ) hν
    exact (schurModule_pairwise q ok hg h hne).false e'
  have hlev (μ) : level (f μ) = level (r₀ (σ μ)) := by
    unfold level
    exact Finset.sum_congr rfl fun a _ => by rw [hr₀, hσ]
  have hsum : ∑ μ, level (r₀ μ) = ∑ μ, level (f μ) := by
    rw [← (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσinj)).sum_comp
      fun μ => level (r₀ μ)]
    exact Finset.sum_congr rfl fun μ _ => (hlev μ).symm
  have heq := (Finset.sum_eq_sum_iff_of_le fun ν _ => hf ν).1 hsum μ₀ (Finset.mem_univ μ₀)
  obtain ⟨l, hl, hlE⟩ := hfmax μ₀ heq.ge
  simpa only [hr₀] using hhw μ₀ _ l hl hlE

/-- Uniqueness of the Schur module amongst all simple highest weight modules. -/
theorem schurModule_unique (μ : Shapes N n) (X : FDRep k (AlgebraOf q m ok))
    (hx : IsHighestWeight q ok (fun j => (μ.1.1.rowLen j : ℤ)) X) :
    Nonempty (X ≅ schurModule q ok hg μ) :=
  IsHighestWeight.nonempty_iso h hx (schurModule_highest q ok hg h μ)

end CatLib.QuantumGroup.GL
