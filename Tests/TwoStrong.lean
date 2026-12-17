/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:29:15 +08:00
-/
import CatLib.TwoCategory.Strong

/-! Bosonic strong fusion, the rank criterion and the loop equivalence. -/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory CatLib.TwoCategory.Gray
namespace TwoStrongTests

universe w v u t
variable {B : Type u} [Bicategory.{w,v} B] [Bicategory.Strict B]
  [∀ X Y : B, Abelian (X ⟶ Y)] {G : MonoidStructure B}

section General
variable {k : Type t} [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]

example (h : IsFusion k G) :
    IsStronglyFusion k G ↔ Nat.card (SimpleClass (EndMonoidal G.unit)) = 1 :=
  h.stronglyFusion_iff_rank_one

example (h : IsStronglyFusion k G) (F H : EndMonoidal G.unit) :
    (G.unitTensor.crossing F H).hom ≫ (G.unitTensor.crossing H F).hom = 𝟙 (F ≫ H) :=
  h.crossing_symmetry F H

example (h : IsStronglyFusion k G) (F H : EndMonoidal G.unit) :
    letI := h.omegaSymmetric
    BraidedCategory.braiding F H = G.unitTensor.crossing F H := rfl

example (h : IsFusion k G) (e : EndMonoidal G.unit ≌ FGModuleCat.{t} k) :
    IsStronglyFusion k G := h.stronglyFusion_of_omega_equivalence e

variable [IsAlgClosed k]

example (h : IsStronglyFusion k G) :
    letI := G.braided
    LinearBraidedEquivalence k (EndMonoidal G.unit) (FGModuleCat.{t} k) :=
  h.omegaEquivalenceSmall

example (h : IsFusion k G) :
    letI := G.braided
    IsStronglyFusion k G ↔ Nonempty
      (LinearBraidedEquivalence k (EndMonoidal G.unit) (FGModuleCat.{t} k)) :=
  h.stronglyFusion_iff_omega_vec

end General

section SameUniverse
variable {k : Type w} [Field k] [IsAlgClosed k] [∀ X Y : B, Linear k (X ⟶ Y)]

example (h : IsStronglyFusion k G) (F : EndMonoidal G.unit) :
    letI := G.braided
    letI := h.finite
    letI := LocallyFiniteSemisimple.finite (k := k) G.unit G.unit
    h.omegaEquivalence.equiv.functor.obj F = FGModuleCat.of k (𝟙 G.unit ⟶ F) := rfl

end SameUniverse
end TwoStrongTests

#print axioms IsStronglyFusion.omega_unique
#print axioms IsFusion.stronglyFusion_iff_rank_one
#print axioms IsStronglyFusion.omega_sumOfUnits
#print axioms IsStronglyFusion.crossing_symmetry
#print axioms IsStronglyFusion.omegaSymmetric
#print axioms IsFusion.stronglyFusion_of_omega_equivalence
#print axioms IsStronglyFusion.omegaEquivalence
#print axioms IsStronglyFusion.omegaEquivalenceSmall
#print axioms IsFusion.stronglyFusion_iff_omega_vec
