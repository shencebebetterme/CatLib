/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:40:22 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.StabilizerAlgebra
public import CatLib.Models.GradedVec.Twist.SubgroupAlgebraCoefficients
public import CatLib.TensorCategory.Module.InternalCompositionElements

/-! # The stabilizer multiplier of a simple module object

Nonzero homogeneous internal endomorphisms of a simple object are isomorphisms
after evaluation. Their products are thus nonzero, and their multiplication
scalars give a trivialization dψ = (ω|H)⁻¹ on the stabilizer.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits GradedVec.SubgroupAlgebra
open scoped MonoidalLeftAction Classical
universe u
variable {k G : Type u} [Field k] [Group G] (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)
local notation "T" => TwistedGradedVec ω hω
variable {M : Type*} [Category.{u} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction (TwistedGradedVec ω hω) M] [LinearModuleCategory (TwistedGradedVec ω hω) M k]
  (i : SimpleClass M) (H : Subgroup G) (finite : (H : Set G).Finite)
local notation "Aₕ" => (GradedVec.supportedLines k (H : Set G) finite : T)

/-- Every nonzero degree-g internal endomorphism of i evaluates to an isomorphism
k_g · i ≅ i, because both of its endpoints are simple. -/
theorem isIso_eval_line {A : T} (rep : ModuleInternalHom T i.rep i.rep A) (g : G)
    (f : homogeneousLine ω hω g ⟶ A) (nz : f ≠ 0) :
    IsIso (rep.actingHomEquiv (homogeneousLine ω hω g) f) := by
  let := simpleAction ω hω M
  let : Simple (homogeneousLine ω hω g ⊙ₗ i.rep) := Simple.of_iso (simpleActionRep ω hω M g i).symm
  let : (actionRight T i.rep).Additive := Functor.additive_of_preserves_binary_products _
  apply isIso_of_hom_simple
  intro z
  apply nz
  apply (rep.actingHomEquiv (homogeneousLine ω hω g)).injective
  exact z.trans (ModuleInternalHom.homEquiv_zero rep).symm

/-- Each product of two nonzero basis elements of [i,i] has nonzero coefficient. -/
theorem end_coefficient_ne_zero (rep : ModuleInternalHom T i.rep i.rep Aₕ) (a b : H) :
    coefficient H finite (rep.composition rep rep).hom a b ≠ 0 := by
  let A : T := GradedVec.supportedLines k (H : Set G) finite
  let f (a : H) : homogeneousLine ω hω a.val ⟶ A := basisInclusion H finite a
  let : (actionRight T i.rep).Additive := Functor.additive_of_preserves_binary_products _
  let iso (a : H) : IsIso (rep.homEquiv (f a)) :=
    isIso_eval_line ω hω i rep a.val (f a) (basisInclusion_ne_zero H finite a)
  let P := homogeneousLine ω hω a.val ⊗ homogeneousLine ω hω b.val
  let prod : P ⟶ A := (f a ⊗ₘ f b) ≫ rep.composition rep rep
  let ev : P ⊙ₗ i.rep ⟶ i.rep := rep.actingHomEquiv P prod
  let : IsIso ev := ModuleInternalHom.isIso_homEquiv_composition rep rep rep (f a) (f b)
  intro z
  have van : prod = 0 := basis_product_zero H finite (rep.composition rep rep).hom a b z
  have zero : ev = 0 := by
    change rep.actingHomEquiv P prod = 0
    rw [van]
    exact ModuleInternalHom.homEquiv_zero rep
  exact Simple.not_isZero i.rep (IsZero.of_epi_eq_zero ev zero)

variable [Finite G] [IsAlgClosed k]

/-- Every indecomposable semisimple Vec_G^ω-module category with a chosen simple i
is module equivalent to Mod(k_ψ[H]), where H = Stab(i) and dψ = (ω|H)⁻¹. -/
theorem exists_twistedSubgroupModuleEquivalence
    (ss : ∀ n : M, IsFiniteSemisimple n) (irr : IsIndecomposableSemisimpleAction (C := T) (M := M)) :
    letI := simpleAction ω hω M
    let S := MulAction.stabilizer G i
    ∃ (ψ : S → S → kˣ) (hψ : IsSubgroupAlgebraCochain ω S ψ),
      Nonempty (ModuleEquivalence T M (RightModules (algebra S (Set.toFinite _) ψ hψ hω).X)) := by
  let := simpleAction ω hω M
  let S := MulAction.stabilizer G i
  let rep := fun n : M => ModuleInternalHom.fusionWitness (C := T) k i.rep n
  let : (actionRight T i.rep).Additive := Functor.additive_of_preserves_binary_products _
  let e := (rep i.rep).ofIsoObj (internalEndIsoStabilizer i (rep i.rep)).symm
  let B := ModuleInternalHom.endAlgebra e
  obtain ⟨ψ, hψ, eq⟩ := exists_cochain_of_algebra S (Set.toFinite _) hω B.mon
    (end_coefficient_ne_zero ω hω i S _ e)
  refine ⟨ψ, hψ, ?_⟩
  have equiv := ModuleInternalHom.reconstructionWithEnd ss irr i rep e
  exact ⟨eq ▸ equiv⟩

end CatLib.TwistedGradedVec
