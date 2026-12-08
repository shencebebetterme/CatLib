module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Commensurable subspaces and Tate lattices -/

@[expose] public section

namespace CatLib

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `U` lies in `W` up to finitely many dimensions if a finite-dimensional supplement `F`
makes `W + F` contain `U` (the relation ≺ in Definition 7.10.9). -/
def AlmostContained (U W : Submodule K V) : Prop :=
  ∃ F : Submodule K V, F.FG ∧ U ≤ W ⊔ F

/-- Two subspaces `U` and `W` are commensurable if each is almost contained in the other. -/
def Commensurable (U W : Submodule K V) : Prop :=
  AlmostContained U W ∧ AlmostContained W U

/-- Finite-dimensional errors add under composition of almost inclusions `U ≺ W ≺ Z`. -/
theorem AlmostContained.trans {U W Z : Submodule K V}
    (hUW : AlmostContained U W) (hWZ : AlmostContained W Z) : AlmostContained U Z := by
  obtain ⟨A, hA, hUA⟩ := hUW
  obtain ⟨B, hB, hWB⟩ := hWZ
  refine ⟨B ⊔ A, hB.sup hA, ?_⟩
  simpa [sup_assoc] using hUA.trans (sup_le_sup_right hWB A)

/-- Commensurability of subspaces of `V` is an equivalence relation. -/
theorem commensurable_equivalence : Equivalence (@Commensurable K V _ _ _) where
  refl U := by
    have h : AlmostContained U U := ⟨⊥, Submodule.fg_bot, le_sup_left⟩
    exact ⟨h, h⟩
  symm h := h.symm
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- An indexed family `lattice` of subspaces of `V` as in Definition 7.10.10.
The last two axioms separate vectors from zero and cover every vector, respectively. -/
structure TateLattices (K V ι : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The chosen lattice for each index. -/
  lattice : ι → Submodule K V
  /-- Any two basic lattices differ by finitely many dimensions. -/
  commensurable : ∀ i j, Commensurable (lattice i) (lattice j)
  /-- Each intersection contains a basic lattice. -/
  directed : ∀ i j, ∃ k, lattice k ≤ lattice i ⊓ lattice j
  /-- Only zero belongs to every lattice. -/
  separated : ⨅ i, lattice i = ⊥
  /-- Each individual vector lies in some lattice. -/
  covers : ∀ v : V, ∃ i, v ∈ lattice i

/-- A subspace `X` is a colattice for a basic lattice `U` if their intersection is
finite-dimensional and their sum has finite codimension (Definition 7.10.19). -/
def IsColatticeAt (X U : Submodule K V) : Prop :=
  (X ⊓ U).FG ∧ FiniteDimensional K (V ⧸ (X ⊔ U))

end CatLib
