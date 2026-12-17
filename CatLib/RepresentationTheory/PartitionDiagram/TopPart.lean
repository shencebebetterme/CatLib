/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:26:39 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.PermutationFactors
public import CatLib.RepresentationTheory.PartitionDiagram.PermutationPart

/-! # The symmetric group quotient of the partition algebra

Discarding all diagrams of lower propagating rank gives a split
surjection onto the group algebra. Its kernel contains every composite
through a shorter row. Composition is written in diagram order, so
the corresponding product in the group algebra is reversed.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory
open scoped Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {A : Type} {t : k} {X Y : Row t}

theorem graph_injective : Function.Injective (graph (A := A) (B := A)) := by
  intro s r h
  ext i
  have a : (graph s).r (.inl i) (.inr (s i)) := rfl
  rw [h] at a
  exact (show r i = s i from a).symm

/-- Project onto permutation diagrams. -/
def topPart : Diagrams k A A →ₗ[k] k[Equiv.Perm A] :=
  Finsupp.linearCombination k fun P =>
    if h : P ∈ Set.range (graph (A := A) (B := A)) then
      MonoidAlgebra.of k _ h.choose else 0

theorem topPart_relabel (σ : Equiv.Perm X) :
    topPart (relabel σ) = MonoidAlgebra.of k _ σ := by
  have h : graph σ ∈ Set.range (graph (A := X) (B := X)) := ⟨σ,rfl⟩
  rw [relabel, diagram, topPart, Finsupp.linearCombination_single, one_smul,
    dite_eq_left h, graph_injective h.choose_spec]

theorem topPart_zero (P : Setoid (X ⊕ X)) (h : P ∉ Set.range graph) :
    topPart (diagram P) = (0 : k[Equiv.Perm X]) := by
  rw [diagram, topPart, Finsupp.linearCombination_single, dite_eq_right h, smul_zero]

theorem topPart_comp (f g : X ⟶ X) : topPart (f ≫ g) = topPart g * topPart f := by
  induction f using hom_induction with
  | zero => simp
  | add _ _ h j => rw [Preadditive.add_comp, map_add, map_add, h, j, mul_add]
  | smul _ _ h => rw [Linear.smul_comp, map_smul, map_smul, h, mul_smul_comm]
  | basis P =>
    induction g using hom_induction with
    | zero => simp
    | add _ _ h j => rw [Preadditive.comp_add, map_add, map_add, h, j, add_mul]
    | smul _ _ h => rw [Linear.comp_smul, map_smul, map_smul, h, smul_mul_assoc]
    | basis Q =>
      by_cases both : P ∈ Set.range graph ∧ Q ∈ Set.range graph
      · obtain ⟨⟨s,rfl⟩,⟨r,rfl⟩⟩ := both
        change topPart (relabel s ≫ relabel r) = topPart (relabel r) * topPart (relabel s)
        rw [relabel_comp, topPart_relabel, topPart_relabel, topPart_relabel, ← map_mul]
        rfl
      have ne : compose P Q ∉ Set.range graph := by
        rintro ⟨a,e⟩
        obtain ⟨⟨s,u⟩,⟨r,v⟩⟩ := permutation_factors e.symm
        exact both ⟨⟨s,u.symm⟩,⟨r,v.symm⟩⟩
      rw [diagram_comp, map_smul, topPart_zero _ ne, smul_zero]
      rcases not_and_or.mp both with p | q
      · rw [topPart_zero _ p, mul_zero]
      · rw [topPart_zero _ q, zero_mul]

theorem topPart_short (lt : Fintype.card Y < Fintype.card X) (f : X ⟶ Y) (g : Y ⟶ X) :
    topPart (f ≫ g) = 0 := by
  induction f using hom_induction with
  | zero => simp
  | add _ _ h j => rw [Preadditive.add_comp, map_add, h, j, add_zero]
  | smul _ _ h => rw [Linear.smul_comp, map_smul, h, smul_zero]
  | basis P =>
    induction g using hom_induction with
    | zero => simp
    | add _ _ h j => rw [Preadditive.comp_add, map_add, h, j, add_zero]
    | smul _ _ h => rw [Linear.comp_smul, map_smul, h, smul_zero]
    | basis Q =>
      have ne : compose P Q ∉ Set.range graph := by
        rintro ⟨σ,e⟩
        exact lt.not_ge (length_of_permutation P Q e.symm)
      rw [diagram_comp, map_smul, topPart_zero _ ne, smul_zero]

/-- The same projection on the embedded row inside the Karoubi envelope. -/
def symbol (X : Row t) : ((rows t).obj X ⟶ (rows t).obj X) →ₗ[k] k[Equiv.Perm X] :=
  topPart ∘ₗ (rowEquiv X X).symm.toLinearMap

theorem symbol_map (f : X ⟶ X) : symbol X ((rows t).map f) = topPart f :=
  congrArg topPart ((rowEquiv X X).symm_apply_apply f)

theorem symbol_comp (a b : (rows t).obj X ⟶ (rows t).obj X) :
    symbol X (a ≫ b) = symbol X b * symbol X a := by
  obtain ⟨f,rfl⟩ := (rows t).map_surjective a
  obtain ⟨g,rfl⟩ := (rows t).map_surjective b
  rw [← Functor.map_comp, symbol_map, symbol_map, symbol_map, topPart_comp]

theorem symbol_short (lt : Fintype.card Y < Fintype.card X)
    (a : (rows t).obj X ⟶ (rows t).obj Y) (b : (rows t).obj Y ⟶ (rows t).obj X) :
    symbol X (a ≫ b) = 0 := by
  obtain ⟨f,rfl⟩ := (rows t).map_surjective a
  obtain ⟨g,rfl⟩ := (rows t).map_surjective b
  rw [← Functor.map_comp, symbol_map, topPart_short lt]

theorem permMap_of (X : Row t) (σ : Equiv.Perm X) :
    permMap X (MonoidAlgebra.of k _ σ) = (rows t).map (relabel σ) := by
  change (rows t).map ((permutationAction X) _).asHom = _
  rw [permutationAction, MonoidAlgebra.lift_of]
  rfl

theorem symbol_permMap (X : Row t) (a : k[Equiv.Perm X]) : symbol X (permMap X a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y i j => rw [map_add, map_add, i, j]
  | single σ b =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul,
      permMap_of, map_smul, symbol_map, topPart_relabel]

theorem permMap_mul (X : Row t) (a b : k[Equiv.Perm X]) :
    permMap X (a*b) = permMap X b ≫ permMap X a := by
  change (rows t).map ((permutationAction X) (a*b)).asHom = _
  rw [map_mul, End.mul_asHom, Functor.map_comp]
  rfl

end CatLib.PartitionDiagram
