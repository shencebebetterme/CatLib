/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:03:18 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.FiberConstants
public import CatLib.TensorCategory.Module.BalancedProducts
public import CatLib.FusionCategory.Pointed.BimoduleInvertible
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Homogeneous generators of invertible bimodules -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra TwoCategory.Pointed
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => basis hω
variable {P Q R : GroupTheoreticalCategory hω H ψ hψ} {g i : G}
set_option backward.isDefEq.respectTransparency false

theorem HasDegree.line (d : HasDegree P g) : ∃ v : L g ⟶ P.X, v ≠ 0 := by
  let : Nontrivial (L g ⟶ P.X) := (GradedVec.fromLineEquiv P.X g).nontrivial_congr.mpr d
  exact exists_ne 0

theorem HasDegree.line_rank (d : HasDegree P g) (p : IsTensorInvertible P) :
    Module.finrank k (L g ⟶ P.X) = 1 := by
  refine (GradedVec.fromLineLinearEquiv P.X g).finrank_eq.trans ?_
  rw [d.finrank_of_invertible p g,inv_mul_cancel,ite_eq_left H.one_mem]

/-- A nonzero homogeneous vector freely generates the right module. -/
theorem projection_isIso (p : IsTensorInvertible P) (Q : D) {x : L g ⟶ P.X} (nx : x ≠ 0) :
    IsIso (x ▷ Q.X ≫ Bimodule.tensorProjection P Q) := by
  let M := Bimodule.right P
  let F := (rightModuleMonad (Alg).X).free
  let : Simple (RightModules.regular (Alg).X) := simple_regular H (Set.toFinite _) ψ hω hψ
  let : Simple (F.obj (L g)) := TwistedGradedVec.simple_freeLine ω hω (Alg).X g
  let : Simple M := simple_right_of_invertible p
  let e := (rightModuleMonad (Alg).X).adj.homEquiv (L g) M
  let f := e.symm x
  have hf : (rightModuleMonad (Alg).X).η.app (L g) ≫ f.f = x := e.apply_symm_apply x
  have nz : f ≠ 0 := by
    intro z
    rw [z] at hf
    change _ ≫ (0 : _ ⟶ P.X) = _ at hf
    exact nx (hf.symm.trans (Limits.comp_zero ..))
  let := isIso_of_hom_simple nz
  rw [← hf]
  exact Bimodule.projection_of_free Q (asIso f)

theorem product_ne_zero (p : IsTensorInvertible P) (e : P ⊗ Q ≅ R)
    {x : L g ⟶ P.X} {y : L i ⟶ Q.X} (nx : x ≠ 0) (ny : y ≠ 0) :
    vertex hω g i rfl ≫ (x ⊗ₘ y) ≫ Bimodule.tensorProjection P Q ≫ e.hom.hom ≠ 0 := by
  let : (tensorLeft (L g)).IsEquivalence := (isTensorInvertible_of_groupFamily (TwistedGradedVec.homogeneousLine ω hω)
    (TwistedGradedVec.lineUnitIso ω hω) (GradedVec.lineTensorIso k) g).isEquivalence_tensorLeft
  let := mono_of_nonzero_from_simple ny
  let : Mono (L g ◁ y) := (tensorLeft (L g)).map_mono y
  let := projection_isIso p Q nx
  let : IsIso e.hom.hom := show IsIso ((Bimod.forget (Alg) (B := Alg)).map e.hom) from inferInstance
  rw [tensorHom_def',Category.assoc,← Category.assoc (x ▷ Q.X)]
  exact fun z => Simple.not_isZero (L (g*i)) (IsZero.of_mono_eq_zero _ z)

theorem product_scalar (p : IsTensorInvertible P) (e : P ⊗ Q ≅ R)
    (r : IsTensorInvertible R) (d : HasDegree R (g*i))
    {x : L g ⟶ P.X} {y : L i ⟶ Q.X} {z : L (g*i) ⟶ R.X}
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0) :
    ∃ a : kˣ, vertex hω g i rfl ≫ (x ⊗ₘ y) ≫ Bimodule.tensorProjection P Q ≫ e.hom.hom =
      (a : k) • z := by
  have n := product_ne_zero p e nx ny
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' z nz).mp (d.line_rank r)
    (vertex hω g i rfl ≫ (x ⊗ₘ y) ≫ Bimodule.tensorProjection P Q ≫ e.hom.hom)
  exact ⟨Units.mk0 a (fun h => n (ha.symm.trans (by rw [h,zero_smul]))),ha.symm⟩

end CatLib.GroupTheoreticalCategory
