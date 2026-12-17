/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:44:29 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.DoubleCosetGrading
import CatLib.FusionCategory.Grading.BimoduleProjector

/-! # Invertible twisted subgroup bimodules

An invertible bimodule takes the regular module to a simple. Conversely,
if the underlying right module is simple then every tensor power remains
simple as a right module. A positive power therefore returns to the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra
open MonoidalLeftAction
open scoped MonoidalLeftAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => TwistedGradedVec.homogeneousLine ω hω

variable {P Q : GroupTheoreticalCategory hω H ψ hψ}
local notation "R" => RightModules.regular (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))

/-- Translating a simple right module by a bimodule simple on the right
again gives a simple right module. -/
theorem simple_right_tensor (p : Simple (Bimodule.right P)) (q : Simple (Bimodule.right Q)) :
    Simple (Bimodule.right (P ⊗ Q)) := by
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  obtain ⟨g,⟨e⟩⟩ := TwistedGradedVec.exists_freeLine_iso ω hω (Alg).X (Bimodule.right P)
  let := (isTensorInvertible_of_groupFamily (TwistedGradedVec.homogeneousLine ω hω)
    (TwistedGradedVec.lineUnitIso ω hω) (GradedVec.lineTensorIso k) g).isEquivalence_actionLeft
      (RightModules (Alg).X)
  let E := actionLeft (RightModules (Alg).X) (L g)
  let t : (tensorByBimodule Q).obj R ≅ Bimodule.right Q :=
    Bimodule.rightIso (Bimod.leftUnitorBimod Q)
  let l := E.mapIso t.symm ≪≫ tensorByBimodule.lineator Q R (L g) ≪≫
    (tensorByBimodule Q).mapIso e
  let : Simple (E.obj (Bimodule.right Q)) := simple_obj E _
  exact Simple.of_iso l.symm

theorem simple_right_of_invertible (p : IsTensorInvertible P) : Simple (Bimodule.right P) := by
  obtain ⟨Q,⟨u⟩,⟨v⟩⟩ := p
  let E := rightModulesEquivalenceOfBimodules P Q u v
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  let : Simple (Bimodule.right ((𝟙_ D) ⊗ P)) := simple_obj E.functor R
  exact Simple.of_iso (Bimodule.rightIso (λ_ P).symm)

private def rotatePower {C : Type*} [Category* C] [MonoidalCategory C] (X : C) :
    (n : ℕ) → tensorPowerObject X n ⊗ X ≅ X ⊗ tensorPowerObject X n
  | 0 => λ_ X ≪≫ (ρ_ X).symm
  | n+1 => α_ X (tensorPowerObject X n) X ≪≫ whiskerLeftIso X (rotatePower X n)

/-- Every occupied degree of an invertible bimodule normalizes H. -/
theorem HasDegree.normalizes {x : G} (hx : HasDegree P x) (p : IsTensorInvertible P) :
    x ∈ Subgroup.normalizer H := by
  obtain ⟨Q,⟨e⟩,⟨d⟩⟩ := p
  have unit := (hasDegree_unit (hω := hω) (hψ := hψ) 1).mpr H.one_mem
  obtain ⟨_,y,_,hy,_⟩ := hasDegree_tensor_iff.mp (unit.of_retract (.ofIso e.symm))
  have xy : x*y ∈ H := (hasDegree_unit (hω := hω) (hψ := hψ) _).mp
    ((hx.mul hy).of_retract (.ofIso e))
  have hInv : HasDegree Q x⁻¹ := hy.transport
    (DoubleCoset.eq.mpr ⟨1,H.one_mem,(x*y)⁻¹,H.inv_mem xy,by group⟩)
  apply Subgroup.mem_normalizer_iff.mpr
  intro z
  constructor
  · intro hz
    have h := hx.transport (y := x*z) (DoubleCoset.eq.mpr ⟨1,H.one_mem,z,hz,by simp⟩)
    exact (hasDegree_unit (hω := hω) (hψ := hψ) _).mp ((h.mul hInv).of_retract (.ofIso e))
  · intro hz
    have h := hInv.transport (y := z*x⁻¹)
      (DoubleCoset.eq.mpr ⟨1,H.one_mem,x*z*x⁻¹,hz,by group⟩)
    simpa only [inv_mul_cancel_right] using (hasDegree_unit (hω := hω) (hψ := hψ) _).mp
      ((h.mul hx).of_retract (.ofIso d))

/-- The underlying right module of an invertible is a free homogeneous line. -/
theorem HasDegree.right_iso {x : G} (hx : HasDegree P x) (p : IsTensorInvertible P) :
    Nonempty ((rightModuleMonad (Alg).X).free.obj (L x) ≅ Bimodule.right P) := by
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  let M := Bimodule.right P
  let V := (rightModuleMonad (Alg).X).free.obj (L x)
  let : Simple M := simple_right_of_invertible p
  let : Simple V := TwistedGradedVec.simple_freeLine ω hω (Alg).X x
  let : Nontrivial (V ⟶ M) :=
    (TwistedGradedVec.freeLineHomEquiv ω hω (Alg).X x M).nontrivial_congr.mpr hx
  obtain ⟨f,hf⟩ := exists_ne (0 : V ⟶ M)
  let := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

theorem HasDegree.finrank_of_invertible {x : G} (hx : HasDegree P x)
    (p : IsTensorInvertible P) (y : G) :
    Module.finrank k (P.X.obj.obj ⟨y⟩) = if x⁻¹*y ∈ H then 1 else 0 := by
  obtain ⟨e⟩ := hx.right_iso p
  let i := (GradedVec.eval k y).mapIso ((rightModuleMonad (Alg).X).forget.mapIso e)
  let t := GradedVec.lineLeftFiber (Alg).X.obj (mul_inv_cancel_left x y)
  exact (i.toLinearEquiv.finrank_eq.symm.trans t.finrank_eq.symm).trans
    (GradedVec.supportedLines_finrank k (H : Set G) (Set.toFinite (H : Set G)) (x⁻¹*y))

variable [IsAlgClosed k] [CharZero k]

/-- Recognition of invertibles without constructing the dual bimodule explicitly. -/
theorem invertible_iff_simple_right (P : D) [Simple P] :
    IsTensorInvertible P ↔ Simple (Bimodule.right P) := by
  refine ⟨simple_right_of_invertible,fun h => ?_⟩
  have pow (n : ℕ) : Simple (Bimodule.right (tensorPowerObject P n)) := by
    induction n with
    | zero => exact simple_regular H (Set.toFinite _) ψ hω hψ
    | succ n ih => exact simple_right_tensor h ih
  obtain ⟨n,f,hf⟩ := exists_tensorPower_from_unit k P
  let Z := tensorPowerObject P (n+1)
  let g : Bimodule.right (𝟙_ D) ⟶ Bimodule.right Z := ⟨f.hom,f.right_act_hom.symm⟩
  have nz : g ≠ 0 := by
    intro e
    apply hf
    apply Bimod.Hom.ext
    refine Eq.trans ?_ (FusionGrading.bimod_zero_hom (k := k) (𝟙_ D) Z).symm
    exact (show g.f = 0 from congrArg Monad.Algebra.Hom.f e)
  let : Simple (Bimodule.right (𝟙_ D)) := pow 0
  let : Simple (Bimodule.right Z) := pow (n+1)
  let := isIso_of_hom_simple nz
  let e := (rightModuleMonad (Alg).X).forget.mapIso (asIso g)
  let t : 𝟙_ D ≅ Z := Bimod.isoOfIso e f.left_act_hom f.right_act_hom
  exact ⟨tensorPowerObject P n,⟨t.symm⟩,⟨rotatePower P n ≪≫ t.symm⟩⟩

/-- One-dimensional fibres on a single right coset suffice for invertibility. -/
theorem invertible_of_finrank (P : D) [Simple P] (x : G)
    (dim : ∀ y, Module.finrank k (P.X.obj.obj ⟨y⟩) = if x⁻¹*y ∈ H then 1 else 0) :
    IsTensorInvertible P := by
  apply (invertible_iff_simple_right P).mpr
  let M := Bimodule.right P
  let V := (rightModuleMonad (Alg).X).free.obj (L x)
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  let : Simple V := TwistedGradedVec.simple_freeLine ω hω (Alg).X x
  have a : HasDegree P x := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank k (P.X.obj.obj ⟨x⟩) by simp [dim])
  let : Nontrivial (V ⟶ M) :=
    (TwistedGradedVec.freeLineHomEquiv ω hω (Alg).X x M).nontrivial_congr.mpr a
  obtain ⟨f,hf⟩ := exists_ne (0 : V ⟶ M)
  obtain ⟨g,e⟩ := ((semisimple_indecomposable hω H ψ hψ).1 M).simple_map_retract hf
  let r : Retract V M := ⟨f,g,e⟩
  have ep (y : Discrete G) : Epi (f.f.hom.app y) := by
    obtain ⟨y⟩ := y
    let s := (r.map (rightModuleMonad (Alg).X).forget).map (GradedVec.eval k y)
    let : Module.Finite k (V.A.obj.obj ⟨y⟩) := V.A.property.2 y
    let : Module.Finite k (M.A.obj.obj ⟨y⟩) := M.A.property.2 y
    have d : Module.finrank k (V.A.obj.obj ⟨y⟩) = Module.finrank k (M.A.obj.obj ⟨y⟩) :=
      (GradedVec.lineLeftFiber (Alg).X.obj (mul_inv_cancel_left x y)).finrank_eq.symm.trans
        ((GradedVec.supportedLines_finrank k (H : Set G) (Set.toFinite _) _).trans (dim y).symm)
    apply (ModuleCat.epi_iff_surjective _).mpr
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := s.i.hom) d).mp
      ((ModuleCat.mono_iff_injective s.i).mp inferInstance)
  have epi : Epi f.f := (GradedVec.IsFinite k G).ι.epi_of_epi_map (NatTrans.epi_of_epi_app f.f.hom)
  let : Epi f := (rightModuleMonad (Alg).X).forget.epi_of_epi_map epi
  let := mono_of_nonzero_from_simple hf
  let := isIso_of_mono_of_epi f
  exact Simple.of_iso (asIso f).symm

/-- A simple is invertible exactly when its carrier has rank one in each
degree of a normalizer coset and vanishes elsewhere. -/
theorem invertible_iff_normalizer_lines (P : D) [Simple P] :
    IsTensorInvertible P ↔ ∃ x ∈ Subgroup.normalizer H, ∀ y,
      Module.finrank k (P.X.obj.obj ⟨y⟩) = if x⁻¹*y ∈ H then 1 else 0 := by
  constructor
  · intro p
    obtain ⟨x,hx⟩ := exists_degree P
    exact ⟨x,hx.normalizes p,hx.finrank_of_invertible p⟩
  · rintro ⟨x,_,dim⟩
    exact invertible_of_finrank P x dim

end CatLib.GroupTheoreticalCategory
