/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:35:49 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.ModuleGrading
public import CatLib.Models.FiniteGroupRepresentations.StabilizerBasis
public import CatLib.RepresentationTheory.Projective.GeneratorAction
public import CatLib.RepresentationTheory.Projective.LinearAction

/-! # Classification of exact module categories over Rep(G)

EGNO 7.12.20 applies the transitive-orbit argument of Example 7.4.10 on
the other side of the Morita equivalence of Example 7.12.19. We compute
there with modules over the regular function algebra. Translation gives
the group action, and the endomorphisms of the carrier of a simple module
give the twisted group algebra of its stabilizer. The columns supply the
lineator of the equivalence with projective representations.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations.ModuleFrame
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj Limits
open scoped MonoidalLeftAction TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u w
variable {k G : Type u} [Field k] [Group G] [Fintype G]
  {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction (FDRep k G) M] [LinearModuleCategory (FDRep k G) M k]
local notation "A" => Mon.X (functionAlgebra k G)
local notation "T" => leftActionMonad M (A)
variable (S : CatLib.LeftActionModules M (functionAlgebra k G).X) (V : FDRep k G)

theorem frame_spans :
    ∃ (ι : Type u) (_ : Fintype ι) (c : ι → (S.A ⟶ V ⊙ₗ S.A))
      (r : ι → (V ⊙ₗ S.A ⟶ S.A)), ∑ i, r i ≫ c i = 𝟙 _ := by
  let b := (Module.finBasis k V).reindex (Equiv.ulift.{u}).symm
  exact ⟨_, inferInstance, fun i => col S V (b i), fun i => coord S V (b.coord i),
    sum_coord_col S V b⟩

/-- A simple function module yields the stabilizer and its normalized multiplier. -/
theorem exists_basis [IsAlgClosed k] [Simple S] :
    ∃ (H : Subgroup G) (ψ : H → H → kˣ) (t : Module.Basis H k (S.A ⟶ S.A)),
      IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ ∧ ψ 1 1 = 1 ∧
      (∀ g : H, t g ∈ degree S g.val) ∧ t 1 = 𝟙 S.A ∧
      ∀ g h, t g ≫ t h = (ψ g h : k) • t (g * h) :=
  exists_stabilizer_basis k G S.A (degree S) (id_mem S) (mul_mem S)
    (isIso_of_mem S) (scalar_of_mem S) (degree_independent S) (degree_spans S)
    (LeftActionModules.carrier_nonzero S)

end CatLib.FiniteGroupRepresentations.ModuleFrame

namespace CatLib.FiniteGroupRepresentations
universe u w
open CategoryTheory MonoidalCategory Limits ModuleFrame

/-- EGNO 7.12.20. Every nonzero indecomposable exact module category
over Rep(G) is linearly module equivalent to projective representations
of a subgroup with a fixed normalized multiplier. The field may have
arbitrary characteristic. We need only local finiteness of the target.
CatLib's indecomposability predicate alone allows the zero category. -/
theorem exists_projectiveRep_equivalence (k G : Type u) [Field k] [IsAlgClosed k]
    [Group G] [Finite G] {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction (FDRep k G) M] [LinearModuleCategory (FDRep k G) M k]
    (ex : IsExactModuleAction (FDRep k G) M)
    (ind : IsIndecomposableModuleCategory k (FDRep k G) M) (nz : ∃ m : M, ¬ IsZero m) :
    ∃ (H : Subgroup G) (ψ : H → H → kˣ),
      IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ ∧ ψ 1 1 = 1 ∧
      ∃ E : ModuleEquivalence (FDRep k G) M (ProjectiveRep ψ), E.toFunctor.Linear k := by
  let := Fintype.ofFinite G
  obtain ⟨S, simple, proj, sep⟩ := exists_projective_separator k G ex ind nz frame_spans
  obtain ⟨H, ψ, t, hψ, h1, deg, one, mul⟩ := exists_basis S
  refine ⟨H, ψ, hψ, h1, ProjectiveRep.homModuleEquivalence ψ S.A t one mul (col S)
    (fun {_ _} p v => col_natural S _ p v) (col_tensor S) (col_unit S)
    (fun g V v => col_covariance S V g.val (t g) (deg g) v)
    (fun V => ⟨fun i => coord S V ((Module.finBasis k V).coord i),
      fun v i => col_coord S V v _, sum_coord_col S V _⟩) sep, ?_⟩
  exact ProjectiveRep.homFunctor_linear ψ S.A t one mul

end CatLib.FiniteGroupRepresentations
