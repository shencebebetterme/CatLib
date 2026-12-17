/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:53:11 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ModuleOrbits
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Coset labels of simple module objects

For an indecomposable semisimple module category and a chosen simple i,
the coset g Stab(i) labels the simple k_g · i. Equivalences intertwine the
actions on simples, so arbitrary choices of basepoints give conjugate stabilizers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction

/-- A module equivalence F carries the permutation by L_g to the same permutation
on the target, since F(L_g · i) ≅ L_g · F(i). -/
theorem ModuleEquivalence.groupFamily_map_smul {C M N G : Type*}
    [Group G] [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [HasZeroMorphisms M] [HasZeroMorphisms N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (F : ModuleEquivalence C M N) (L : G → C) (u : L 1 ≅ 𝟙_ C)
    (p : ∀ a b, L a ⊗ L b ≅ L (a*b)) (g : G) (i : SimpleClass M) :
    letI := groupFamilySimpleAction M L u p
    letI := groupFamilySimpleAction N L u p
    SimpleClass.mapEquivalence F.toFunctor (g • i) = g • SimpleClass.mapEquivalence F.toFunctor i := by
  let := groupFamilySimpleAction M L u p
  let := groupFamilySimpleAction N L u p
  let j := SimpleClass.mapEquivalence F.toFunctor i
  let e := SimpleClass.mapRepIso F.toFunctor (g • i) ≪≫
    F.toFunctor.mapIso (groupFamilySimpleActionRep M L u p g i) ≪≫
    (Functor.LeftLinear.μₗIso F.toFunctor (L g) i.rep).symm ≪≫
    (actionLeft N (L g)).mapIso (SimpleClass.mapRepIso F.toFunctor i).symm ≪≫
    (groupFamilySimpleActionRep N L u p g j).symm
  simpa [j] using SimpleClass.of_eq_iff.mpr ⟨e⟩

namespace TwistedGradedVec
universe u
variable {k G : Type u} [Field k] [Group G] (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)
local notation "T" => TwistedGradedVec ω hω
variable {M N : Type*} [Category* M] [Abelian M] [MonoidalLeftAction (TwistedGradedVec ω hω) M]
  [Category* N] [Abelian N] [MonoidalLeftAction (TwistedGradedVec ω hω) N]

/-- In an indecomposable semisimple action the map gH ↦ [k_g · i] is bijective. -/
def cosetSimpleEquiv [∀ m : M, (actionRight T m).Additive]
    (ss : ∀ m : M, IsFiniteSemisimple m) (irr : IsIndecomposableSemisimpleAction (C := T) (M := M))
    (i : SimpleClass M) :
    letI := simpleAction ω hω M
    (G ⧸ MulAction.stabilizer G i) ≃ SimpleClass M := by
  let := simpleAction ω hω M
  apply Equiv.ofBijective (MulAction.ofQuotientStabilizer G i)
  refine ⟨MulAction.injective_ofQuotientStabilizer G i, fun j => ?_⟩
  obtain ⟨g, eq⟩ := ((indecomposable_iff_pretransitive ω hω M ss).mp irr).exists_smul_eq i j
  exact ⟨QuotientGroup.mk g, eq⟩

/-- For a module equivalence F and any simple objects i and j in its source and
indecomposable target, Stab(j) = g Stab(i) g⁻¹ for some g ∈ G. -/
theorem exists_conjugate_stabilizers [∀ n : N, (actionRight T n).Additive]
    (ss : ∀ n : N, IsFiniteSemisimple n) (irr : IsIndecomposableSemisimpleAction (C := T) (M := N))
    (F : ModuleEquivalence T M N) (i : SimpleClass M) (j : SimpleClass N) :
    letI := simpleAction ω hω M
    letI := simpleAction ω hω N
    ∃ g : G, MulAction.stabilizer G j = (MulAction.stabilizer G i).map (MulAut.conj g).toMonoidHom := by
  let := simpleAction ω hω M
  let := simpleAction ω hω N
  let e := SimpleClass.equivOfEquivalence F.toFunctor.asEquivalence
  have equivariance (g : G) : e (g • i) = g • e i :=
    F.groupFamily_map_smul (homogeneousLine ω hω) (lineUnitIso ω hω) (GradedVec.lineTensorIso k) g i
  have stab : MulAction.stabilizer G (e i) = MulAction.stabilizer G i := by
    ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← equivariance, e.injective.eq_iff]
  obtain ⟨g, rfl⟩ := ((indecomposable_iff_pretransitive ω hω N ss).mp irr).exists_smul_eq (e i) j
  exact ⟨g, (MulAction.stabilizer_smul_eq_stabilizer_map_conj g (e i)).trans (by rw [stab])⟩

end TwistedGradedVec
end CatLib
