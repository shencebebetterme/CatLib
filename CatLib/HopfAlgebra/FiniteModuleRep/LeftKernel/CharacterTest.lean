/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:12:04 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.IntegralTest
public import CatLib.HopfAlgebra.Transport
public import CatLib.FusionCategory.Grading.IndexInclusion

/-! # Detecting left kernels by restrictions of characters -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory Coalgebra FiniteModuleRep LeftCoideal HopfAlgebra IntegralPairing
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {𝕜 H : Type u} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Ring H] [HopfAlgebra 𝕜 H] [FiniteDimensional 𝕜 H]
    [IsSemisimpleRing H] [Fintype (SimpleClass (FiniteModuleRep 𝕜 H))]
local notation "C" => FiniteModuleRep 𝕜 H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance characterTestFusion : FusionCategory 𝕜 (C) := semisimpleFusion 𝕜 H
local notation "K" => fusionMatrixAlgebra («C» := FiniteModuleRep 𝕜 H) 𝕜

variable (X : FiniteModuleRep 𝕜 H)
local notation "S" => generated 𝕜 X
local notation "E" => image 𝕜 (S)
local notation "Q" => quotient 𝕜 (S)

omit [IsAlgClosed 𝕜] in
/-- An integral character takes algebraic values. Only this subfield
needs to be embedded in the complex numbers for the spectral argument. -/
theorem complex_values {A : Type*} [Ring A] [Module.Finite ℤ A] (μ : A →+* 𝕜) :
    ∃ χ : A →+* ℂ, ∀ a : A, ∀ n : ℕ, χ a = (n : ℂ) ↔ μ a = (n : 𝕜) := by
  let L := algebraicClosure ℚ 𝕜
  let ν : A →+* L := μ.codRestrict L fun a =>
    mem_algebraicClosure_iff'.mpr (((IsIntegral.of_finite ℤ a).map μ.toIntAlgHom).tower_top (A := ℚ))
  let σ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨σ.toRingHom.comp ν,fun a n => ?_⟩
  change σ (ν a) = _ ↔ _
  rw [← map_natCast σ n]
  refine (show σ (ν a) = σ n ↔ ν a = n from σ.injective.eq_iff).trans ?_
  exact (L.subtype.injective.eq_iff).symm.trans (by rw [map_natCast];rfl)

theorem kernel_propagates (μ : K →+* 𝕜)
    (h : μ (fusionObjectClass 𝕜 X) = Module.finrank 𝕜 X.V)
    (Y : C) (hy : (S).property Y) :
    μ (fusionObjectClass 𝕜 Y) = Module.finrank 𝕜 Y.V := by
  let T := powerClasses 𝕜 X
  let := T.fusionCategory
  let := SimpleClass.fintype 𝕜 T.Category
  let : Module.Finite ℤ (K) := Module.Finite.of_basis (fusionClassBasis 𝕜)
  obtain ⟨χ,w⟩ := complex_values μ
  replace h := (w _ _).mpr h
  apply (w _ _).mp
  let ν := χ.comp T.fusionInclusion
  have aux (Z : T.Category) : ν (fusionObjectClass 𝕜 Z) = χ (fusionObjectClass 𝕜 Z.obj) :=
    congrArg χ (T.fusionInclusion_obj Z)
  have dim (Z : T.Category) :
      ((fusionBasedRingData («C» := T.Category) 𝕜).fpDim (fusionObjectClass 𝕜 Z) : ℂ) =
      Module.finrank 𝕜 Z.obj.V := by
    rw [← fusionFPDim_eq_basedRing,← fusionFPDim_map 𝕜 T.property.ι
      (fun _ _ => Iso.refl _) (Iso.refl _),fusionFPDim_eq_finrank_of_tensorFunctor
      (FiniteModuleRep.forget 𝕜 H) (fun W => W.finite),Complex.ofReal_natCast]
    rfl
  have hx := (powerClasses.generates 𝕜 X).trivialKernel 𝕜 ν
    ((aux _).trans (h.trans (dim (powerClasses.generator 𝕜 X)).symm))
  let Z : T.Category := ⟨Y,hy⟩
  exact (aux Z).symm.trans ((hx _).trans (dim Z))

/-- The regular representation of the Hopf quotient on a small vector space. -/
def quotientRegular : C where
  V := ModuleCat.of 𝕜 (Fin (Module.finrank 𝕜 (E)) → 𝕜)
  ρ := ((Module.finBasis 𝕜 (E)).equivFun.conjAlgEquiv 𝕜).toAlgHom.comp
    ((Algebra.lmul 𝕜 (E)).comp (Q).toAlgHom)

omit [CharZero 𝕜] in
theorem quotientRegular_mem : (S).property (quotientRegular X) := by
  rw [generated_eq,powerClasses.property_eq,leftKernel.generated_iff]
  intro a ha x
  have w : (quotientRegular X).ρ a =
      algebraMap 𝕜 (Module.End 𝕜 (quotientRegular X).V) (counit (R := 𝕜) a) := by
    unfold quotientRegular
    simp only [AlgHom.comp_apply,BialgHom.coe_toAlgHom,quotient_scalar 𝕜 X ha,
      AlgHom.commutes]
  rw [w,Algebra.algebraMap_eq_smul_one]
  rfl

omit [CharZero 𝕜] in
theorem quotientRegular_trace (a : H) :
    LinearMap.trace 𝕜 _ ((quotientRegular X).ρ a) = (regularCharacter 𝕜 (E)).ofConv ((Q) a) :=
  LinearMap.trace_conj' (LinearMap.mulLeft 𝕜 ((Q) a)) (Module.finBasis 𝕜 (E)).equivFun

theorem quotient_involutive : (antipode 𝕜 (A := E)) ^ 2 = 1 := by
  apply LinearMap.ext
  intro y
  obtain ⟨a,rfl⟩ := quotient_surjective 𝕜 (S) y
  change antipode 𝕜 (antipode 𝕜 ((Q) a)) = (Q) a
  rw [antipode_bialgHom,antipode_bialgHom]
  exact congrArg (Q) (DFunLike.congr_fun (antipode_sq_eq_one 𝕜 H) a)

/-- On a simple double summand V this is the expansion coefficient of
the character in the counit projections of Burciu (5.4). -/
def Labels (V : Submodule 𝕜 H)
    (μ : fusionMatrixAlgebra («C» := FiniteModuleRep 𝕜 H) 𝕜 →+* 𝕜) : Prop :=
  ∀ (Y : C) (v : H), v ∈ V → LinearMap.trace 𝕜 _ (Y.ρ v) =
    counit (R := 𝕜) v * μ (fusionObjectClass 𝕜 Y)

theorem kernel_iff {V : Submodule 𝕜 H} (h : Stable V) (nz : V ≠ ⊥)
    {μ : K →+* 𝕜} (label : Labels V μ) :
    μ (fusionObjectClass 𝕜 X) = Module.finrank 𝕜 X.V ↔ V ≤ (leftKernel X).toSubmodule := by
  constructor
  · intro w
    have t (y : E) (hy : y ∈ V.map (Q).toLinearMap) :
        (regularCharacter 𝕜 (E)).ofConv y = counit (R := 𝕜) y * (Module.finrank 𝕜 (E) : 𝕜) := by
      obtain ⟨a,ha,rfl⟩ := hy
      change (regularCharacter 𝕜 (E)).ofConv ((Q) a) =
        counit (R := 𝕜) (restrict 𝕜 (S) a) * _
      rw [counit_restrict,← quotientRegular_trace,label _ _ ha,
        kernel_propagates X μ w _ (quotientRegular_mem X)]
      exact congrArg (fun n : ℕ => counit (R := 𝕜) a * (n : 𝕜))
        (Module.finBasis 𝕜 (E)).equivFun.finrank_eq.symm
    intro a ha
    apply (quotient_leg 𝕜 X a).mpr
    intro f
    have z := scalar_of_regular (h.map (Q)) (quotient_involutive X) t
      (Submodule.mem_map_of_mem (f := (Q).toLinearMap) (h a ha f))
    change (Q) _ = algebraMap 𝕜 (E) (counit (R := 𝕜) (restrict 𝕜 (S) (leg f a))) at z
    rwa [counit_restrict,leg_counit] at z
  intro hv
  obtain ⟨v,hv',e⟩ := h.exists_normalized nz
  have z := label X v hv'
  have r : X.ρ v = 1 := LinearMap.ext fun x => by
    rw [leftKernel.acts (M := X) (hv hv'),e,one_smul]; rfl
  rw [e,one_mul,r,LinearMap.trace_one] at z
  exact z.symm

end CatLib.HopfImage
