/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:53:48 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Symmetric
public import CatLib.TwoCategory.Pointed.Boundary
public import CatLib.TwoCategory.Pointed.Pattern

/-! # Three finite gauge theories

The three presentations below are products of actual module bicategories.
For each we give a simple boundary sector and a Lagrangian algebra of the
reduced twisted double. The last calculation uses a nonconstant diagonal
trivialization on the Klein group.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed
open CategoryTheory
open scoped Classical

namespace Boundary
variable {G : Type} [Group G] [Finite G] {S : Subgroup G}
    (g : S) {π : G → G → G → G → ℂˣ} (h : IsFourCocycle π)
    (t : Pentagon.Trivialization π S)

/-- The rank is the index of the intersection within the centralizer. -/
theorem rank : Nat.card (SimpleClass (sector g h t)) =
    Nat.card (↥(Stab g.val)) / Nat.card (↥(Stab g)) := by
  rw [← Nat.card_congr (labels g h t), ← Subgroup.index_eq_card, Subgroup.index_eq_card_div,
    Nat.card_congr (inside g).toEquiv]

end Boundary

namespace Examples
open Binary CatLib.TwoCategory.Pointed.Symmetric
abbrev untwisted (G : Type) [Group G] := trivial_four (G := G) (A := ℂˣ)

/-- Constant subgroup associator for the untwisted bulk. -/
def plain {G : Type} [Group G] (S : Subgroup G) :
    Pentagon.Trivialization (fun _ _ _ _ => (1 : ℂˣ)) S :=
  Boundary.flat (by intros; rfl)

abbrev cyclicDouble := HigherDouble (untwisted Bit) (abelian Bit)
abbrev kleinDouble := HigherDouble (cocycle ℂ) (abelian Klein)
abbrev permutationDouble := HigherDouble (untwisted S₃) Symmetric.table

/-- The nonzero cyclic flux at the full subgroup. -/
def odd : (⊤ : Subgroup Bit) := ⟨.ofAdd 1, trivial⟩

/-- The transposition wall at vacuum flux. -/
def wall : Stab t := 1

/-- The order-two diagonal inside the binary square. -/
def diagonal : Subgroup Klein := (MonoidHom.fst Bit Bit * MonoidHom.snd Bit Bit).ker

def pair : diagonal := ⟨e₁*e₂, show (e₁*e₂).1 * (e₁*e₂).2 = 1 by decide⟩

theorem proper : diagonal ≠ ⊤ := by
  intro e
  have h : e₁ ∈ diagonal := e.symm ▸ (show e₁ ∈ (⊤ : Subgroup Klein) from trivial)
  exact (by decide : e₁.1 * e₁.2 ≠ 1) h

/-- The normalized diagonal cochain uses the unit `i` with `i² = -1`. -/
def diagonalBoundary : Pentagon.Trivialization (twist ℂ) diagonal :=
  boundary ℂ proper (Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.ext (by simp))

/-- A direct check of the only nontrivial triple of the boundary associator. -/
theorem diagonal_scalar : (diagonalBoundary.j pair pair pair : ℂ) = Complex.I := by
  have p : pair ≠ 1 := fun e => (by decide : e₁ * e₂ ≠ 1) (congrArg Subtype.val e)
  simp [diagonalBoundary, boundary, p, show pair.val = e₁ * e₂ from rfl]

/-- Explicit objects in one block of each of the three doubles. -/
def cyclicSector : Sector (untwisted Bit) odd.val :=
  Boundary.sector odd _ (plain _)

def diagonalSector : Sector (cocycle ℂ) pair.val :=
  Boundary.sector pair _ diagonalBoundary

def transpositionSector : Sector (untwisted S₃) wall.val :=
  Boundary.sector wall _ (plain _)

theorem simple_sectors :
    SimpleObject cyclicSector ∧ SimpleObject diagonalSector ∧ SimpleObject transpositionSector :=
  ⟨Boundary.simple odd _ (plain _), Boundary.simple pair _ diagonalBoundary,
    Boundary.simple wall _ (plain _)⟩

theorem identity_stabilizer {G : Type} [Group G] :
    Nat.card (↥(Stab (1 : G))) = Nat.card G := by
  rw [show Stab (1 : G) = ⊤ by ext; simp [Subgroup.mem_centralizer_singleton_iff]]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

theorem abelian_stabilizer {G : Type} [CommGroup G] (g : G) :
    Nat.card (↥(Stab g)) = Nat.card G := by
  rw [show Stab g = ⊤ by ext; simp [Subgroup.mem_centralizer_singleton_iff, mul_comm]]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

theorem diagonal_card : Nat.card (↥diagonal) = 2 := by
  change Set.ncard (diagonal : Set Klein) = 2
  have eq : (diagonal : Set Klein) = {1, e₁*e₂} :=
    Set.ext (by
      change ∀ x : Klein, x.1 * x.2 = 1 ↔ x = 1 ∨ x = e₁*e₂
      decide)
  rw [eq, Set.ncard_pair (by decide)]

/-- Exact numbers of simple classes in the three underlying module categories. -/
theorem ranks :
    Nat.card (SimpleClass cyclicSector) = 1 ∧ Nat.card (SimpleClass diagonalSector) = 2 ∧
      Nat.card (SimpleClass transpositionSector) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cyclicSector, Boundary.rank, abelian_stabilizer, abelian_stabilizer,
      Nat.card_congr (Subgroup.topEquiv (G := Bit)).toEquiv, Nat.div_self (Nat.card_pos)]
  · rw [diagonalSector, Boundary.rank, abelian_stabilizer, abelian_stabilizer, diagonal_card]
    have h : Nat.card Klein = 4 := by rw [Nat.card_eq_fintype_card]; decide
    rw [h]
  · rw [transpositionSector, Boundary.rank]
    change Nat.card (↥(Stab (1 : S₃))) / Nat.card (↥(Stab (1 : Stab t))) = 3
    rw [identity_stabilizer, identity_stabilizer, ← Nat.card_congr RankSix.symmetricDegrees,
      Nat.card_fin, show Nat.card (↥(Stab t)) = 2 from orders 1]

attribute [local instance] Fintype.ofFinite

/-- Lagrangian algebras in the three fixed-holonomy line categories. -/
abbrev cyclicAlgebra := Boundary.condensate odd (untwisted Bit) (plain _) normalized_one
abbrev diagonalAlgebra := Boundary.condensate pair (cocycle ℂ) diagonalBoundary (normalized ℂ)
abbrev transpositionAlgebra := Boundary.condensate wall (untwisted S₃) (plain _) normalized_one

theorem lagrangians : IsLagrangianAlgebra ℂ cyclicAlgebra.X ∧
    IsLagrangianAlgebra ℂ diagonalAlgebra.X ∧ IsLagrangianAlgebra ℂ transpositionAlgebra.X :=
  ⟨Boundary.lagrangian odd _ (plain _) _, Boundary.lagrangian pair _ diagonalBoundary _,
    Boundary.lagrangian wall _ (plain _) _⟩

end Examples
end CatLib.TwoCategory.Pointed
