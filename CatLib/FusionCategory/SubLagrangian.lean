/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:18:23 +08:00
-/
module

public import CatLib.FusionCategory.CondensableOrder
public import CatLib.FusionCategory.LagrangianTransport
public import Mathlib.Data.Set.Card

/-! # Sub-Lagrangian algebras and their Lagrangian extensions

A sub-Lagrangian algebra is maximal among non-Lagrangian connected étale
algebras. We count isomorphism classes of targets B of algebra embeddings
A ↪ B, forgetting the choice of embedding. See Gai, Schäfer-Nameki and
Warman, *Twin Algebras*, Corollary II.12, https://arxiv.org/abs/2605.31602.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (A : Mon C)

/-- A is connected étale, is not Lagrangian, and any extension A ↪ B
with B connected étale and non-Lagrangian has A ≅ B as algebras. -/
structure IsSubLagrangianAlgebra : Prop where
  etale : IsConnectedEtaleAlgebraObject k A.X
  nonlagrangian : ¬ IsLagrangianAlgebra k A.X
  maximal : ∀ B : Mon C, IsConnectedEtaleAlgebraObject k B.X → ¬ IsLagrangianAlgebra k B.X →
    Nonempty (A ⟶ B) → Nonempty (A ≅ B)

/-- The set of ambient algebra classes [B] with B Lagrangian and A ↪ B. -/
def lagrangianExtensions : Set (CondensableAlgebraClass k C) :=
  { b | ∃ (B : Mon C) (lag : IsLagrangianAlgebra k B.X),
    Nonempty (A ⟶ B) ∧ b = CondensableAlgebraClass.of lag.1 }

variable {k A} {B D : Mon C}

variable (k) in
/-- Changing the presentation of A preserves the set of extension classes. -/
theorem lagrangianExtensions_congr (i : A ≅ B) : lagrangianExtensions k A = lagrangianExtensions k B := by
  ext b
  constructor
  · rintro ⟨L,lag,⟨f⟩,rfl⟩
    exact ⟨L,lag,⟨i.inv ≫ f⟩,rfl⟩
  · rintro ⟨L,lag,⟨f⟩,rfl⟩
    exact ⟨L,lag,⟨i.hom ≫ f⟩,rfl⟩

/-- A singleton set of Lagrangian extensions forces any two targets
to be isomorphic in Mon(C), with no condition on the chosen maps from A. -/
theorem iso_of_unique_lagrangianExtension (one : (lagrangianExtensions k A).ncard = 1)
    (b : IsLagrangianAlgebra k B.X) (d : IsLagrangianAlgebra k D.X)
    (f : Nonempty (A ⟶ B)) (g : Nonempty (A ⟶ D)) : Nonempty (B ≅ D) := by
  obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp one
  have eb : CondensableAlgebraClass.of b.1 ∈ lagrangianExtensions k A := ⟨B,b,f,rfl⟩
  have ed : CondensableAlgebraClass.of d.1 ∈ lagrangianExtensions k A := ⟨D,d,g,rfl⟩
  rw [hx,Set.mem_singleton_iff] at eb ed
  exact (CondensableAlgebraClass.of_eq_of_iff b.1 d.1).mp (eb.trans ed.symm)

/-- Maximality among non-Lagrangian algebras is invariant under algebra isomorphism. -/
theorem IsSubLagrangianAlgebra.of_iso (s : IsSubLagrangianAlgebra k A) (i : A ≅ B) :
    IsSubLagrangianAlgebra k B := by
  let e : A.X ≅ B.X := (Mon.forget _).mapIso i
  let : IsMonHom e.hom := i.hom.isMonHom_hom
  let : IsMonHom e.symm.hom := i.inv.isMonHom_hom
  refine ⟨s.etale.of_iso e,fun lag => s.nonlagrangian (lag.of_iso e.symm),?_⟩
  rintro L et ne ⟨f⟩
  obtain ⟨j⟩ := s.maximal L et ne ⟨i.hom ≫ f⟩
  exact ⟨i.symm ≪≫ j⟩

end CatLib
