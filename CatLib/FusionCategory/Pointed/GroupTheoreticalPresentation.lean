/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:11:01 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.GroupTheoretical
public import CatLib.FusionCategory.Pointed.Classification
public import CatLib.FusionCategory.Pointed.StabilizerMultiplier
public import CatLib.FusionCategory.Center.MoritaCriterion

/-! # Exhaustion of group-theoretical fusion categories

Identify the pointed Morita partner with Vec_G^ω. A simple object of the
Morita module category gives the stabilizer subgroup H and its multiplication
cochain ψ. Eilenberg–Watts then identifies the original fusion category with
the actual category of k_ψ[H]-bimodules, with its relative tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open scoped Classical
universe u v

/-- Two tensor categories presenting the same module endofunctor category
are linearly tensor equivalent by composing the two Morita comparisons. -/
theorem MoritaDualEquivalence.equivalentPartner {k : Type*} [Field k] {C B D M : Type*}
    [Category* C] [Category* B] [Category* D] [Category* M] [MonoidalCategory C]
    [MonoidalCategory B] [MonoidalCategory D] [Abelian B] [Abelian D] [Abelian M]
    [Linear k B] [Linear k D] [Linear k M] [MonoidalLeftAction C M]
    [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft M X).Linear k]
    [Abelian C] [Linear k C]
    (p : MoritaDualEquivalence (C := C) (D := B) k M) (q : MoritaDualEquivalence (C := C) (D := D) k M) :
    ∃ e : B ≌ D, e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  let := q.equiv.inverseMonoidal
  let t := p.equiv.trans q.equiv.symm
  let : t.functor.Linear k := inferInstanceAs ((p.equiv.functor ⋙ q.equiv.inverse).Linear k)
  let F := unreversedFunctor t.functor
  let : F.Linear k := inferInstanceAs ((mopFunctor B ⋙ t.functor ⋙ unmopFunctor D).Linear k)
  exact ⟨F.asEquivalence, inferInstanceAs (F.Linear k), ⟨inferInstanceAs F.Monoidal⟩⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Type v} [Category.{u} C] [FusionCategory k C]

/-- A Morita equivalence from Vec_G^ω to C produces subgroup data and a
k-linear tensor equivalence C ≃ Bimod(k_ψ[H],k_ψ[H]). -/
theorem exists_subgroupPresentation_of_morita {G : Type u} [Group G] [Finite G]
    (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)
    (mor : AreCategoricallyMoritaEquivalent.{u+1,u} k (TwistedGradedVec ω hω) C) :
    ∃ (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)
      (e : C ≌ GroupTheoreticalCategory hω H ψ hψ), e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  obtain ⟨M, cat, ab, lin, act, lmod, ex, ⟨p⟩⟩ := mor
  let T := TwistedGradedVec ω hω
  let : Projective (𝟙_ T) := projective_of_semisimple (IsMultifusionCategory.semisimple (C := TwistedGradedVec ω hω) (k := k)) _
  let ss := ex.semisimple k
  let i := Classical.choice (p.nonempty_simples ss)
  let := TwistedGradedVec.simpleAction ω hω M
  let H := MulAction.stabilizer G i
  obtain ⟨ψ, hψ, ⟨K⟩⟩ := TwistedGradedVec.exists_twistedSubgroupModuleEquivalence ω hω i ss (p.indecomposable ss)
  let A := GradedVec.SubgroupAlgebra.algebra H (Set.toFinite _) ψ hψ hω
  let : K.toFunctor.Linear k := ModuleFunctor.linearOfAction k K.toModuleFunctor
  let : Simple (RightModules.regular A.X) := GradedVec.SubgroupAlgebra.simple_regular H (Set.toFinite _) ψ hω hψ
  let : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  let q := bimoduleMoritaDual k A (GroupTheoreticalCategory.separable hω H ψ hψ)
    (GradedVec.SubgroupAlgebra.semisimple_indecomposable hω H ψ hψ).2
  exact ⟨H, ψ, hψ, (p.transport K).equivalentPartner q⟩

/-- Every group-theoretical fusion category over algebraically closed k of
characteristic zero is linearly tensor equivalent to C(G,ω,H,ψ). -/
theorem IsGroupTheoreticalFusion.exists_bimodulePresentation (h : IsGroupTheoreticalFusion k C) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)
      (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)
      (e : C ≌ GroupTheoreticalCategory hω H ψ hψ), e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  obtain ⟨P, pt, centers⟩ := h
  let := PointedFusionCategory.ofExisting k P.carrier pt
  obtain ⟨G, group, finite, ω, hω, F, hlin, ⟨tensor⟩⟩ := PointedFusionCategory.exists_twistedGradedEquivalence (C := P.carrier) k
  obtain ⟨E⟩ := centers.nonempty_linearBraidedEquivalence
  let Z := E.trans (FusionCenter.braidedEquivalence F).symm
  exact ⟨G, group, finite, ω, hω, exists_subgroupPresentation_of_morita ω hω Z.moritaOfCenters⟩

end CatLib
