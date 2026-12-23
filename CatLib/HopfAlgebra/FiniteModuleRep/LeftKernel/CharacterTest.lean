/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:12:04 +08:00
-/
module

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

variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H]
    [IsSemisimpleRing H] [Fintype (SimpleClass (FiniteModuleRep ℂ H))]
local notation "C" => FiniteModuleRep ℂ H
local instance : RigidCategory (C) := rigidCategory (finite_antipode_bijective ℂ H)
local instance : FusionCategory ℂ (C) := semisimpleFusion ℂ H
local notation "K" => fusionMatrixAlgebra («C» := FiniteModuleRep ℂ H) ℂ

variable (X : FiniteModuleRep ℂ H)
local notation "S" => generated ℂ X
local notation "E" => image ℂ (S)
local notation "Q" => quotient ℂ (S)

theorem kernel_propagates (μ : K →+* ℂ)
    (h : μ (fusionObjectClass ℂ X) = Module.finrank ℂ X.V)
    (Y : C) (hy : (S).property Y) :
    μ (fusionObjectClass ℂ Y) = Module.finrank ℂ Y.V := by
  let T := powerClasses ℂ X
  let := T.fusionCategory
  let := SimpleClass.fintype ℂ T.Category
  let ν := μ.comp T.fusionInclusion
  have aux (Z : T.Category) : ν (fusionObjectClass ℂ Z) = μ (fusionObjectClass ℂ Z.obj) :=
    congrArg μ (T.fusionInclusion_obj Z)
  have dim (Z : T.Category) :
      ((fusionBasedRingData («C» := T.Category) ℂ).fpDim (fusionObjectClass ℂ Z) : ℂ) =
      Module.finrank ℂ Z.obj.V := by
    rw [← fusionFPDim_eq_basedRing,← fusionFPDim_map ℂ T.property.ι
      (fun _ _ => Iso.refl _) (Iso.refl _),fusionFPDim_eq_finrank_of_tensorFunctor
      (FiniteModuleRep.forget ℂ H) (fun W => W.finite),Complex.ofReal_natCast]
    rfl
  have hx := (powerClasses.generates ℂ X).trivialKernel ℂ ν
    ((aux _).trans (h.trans (dim (powerClasses.generator ℂ X)).symm))
  let Z : T.Category := ⟨Y,hy⟩
  exact (aux Z).symm.trans ((hx _).trans (dim Z))

/-- The regular representation of the Hopf quotient on a small vector space. -/
def quotientRegular : C where
  V := ModuleCat.of ℂ (Fin (Module.finrank ℂ (E)) → ℂ)
  ρ := ((Module.finBasis ℂ (E)).equivFun.conjAlgEquiv ℂ).toAlgHom.comp
    ((Algebra.lmul ℂ (E)).comp (Q).toAlgHom)

theorem quotientRegular_mem : (S).property (quotientRegular X) := by
  rw [generated_eq,powerClasses.property_eq,leftKernel.generated_iff]
  intro a ha x
  have w : (quotientRegular X).ρ a =
      algebraMap ℂ (Module.End ℂ (quotientRegular X).V) (counit (R := ℂ) a) := by
    unfold quotientRegular
    simp only [AlgHom.comp_apply,BialgHom.coe_toAlgHom,quotient_scalar ℂ X ha,
      AlgHom.commutes]
  rw [w,Algebra.algebraMap_eq_smul_one]
  rfl

theorem quotientRegular_trace (a : H) :
    LinearMap.trace ℂ _ ((quotientRegular X).ρ a) = (regularCharacter ℂ (E)).ofConv ((Q) a) :=
  LinearMap.trace_conj' (LinearMap.mulLeft ℂ ((Q) a)) (Module.finBasis ℂ (E)).equivFun

theorem quotient_involutive : (antipode ℂ (A := E)) ^ 2 = 1 := by
  apply LinearMap.ext
  intro y
  obtain ⟨a,rfl⟩ := quotient_surjective ℂ (S) y
  change antipode ℂ (antipode ℂ ((Q) a)) = (Q) a
  rw [antipode_bialgHom,antipode_bialgHom]
  exact congrArg (Q) (DFunLike.congr_fun (antipode_sq_eq_one ℂ H) a)

/-- On a simple double summand V this is the expansion coefficient of
the character in the counit projections of Burciu (5.4). -/
def Labels (V : Submodule ℂ H)
    (μ : fusionMatrixAlgebra («C» := FiniteModuleRep ℂ H) ℂ →+* ℂ) : Prop :=
  ∀ (Y : C) (v : H), v ∈ V → LinearMap.trace ℂ _ (Y.ρ v) =
    counit (R := ℂ) v * μ (fusionObjectClass ℂ Y)

theorem kernel_iff {V : Submodule ℂ H} (h : Stable V) (nz : V ≠ ⊥)
    {μ : K →+* ℂ} (label : Labels V μ) :
    μ (fusionObjectClass ℂ X) = Module.finrank ℂ X.V ↔ V ≤ (leftKernel X).toSubmodule := by
  constructor
  · intro w
    have t (y : E) (hy : y ∈ V.map (Q).toLinearMap) :
        (regularCharacter ℂ (E)).ofConv y = counit (R := ℂ) y * (Module.finrank ℂ (E) : ℂ) := by
      obtain ⟨a,ha,rfl⟩ := hy
      change (regularCharacter ℂ (E)).ofConv ((Q) a) =
        counit (R := ℂ) (restrict ℂ (S) a) * _
      rw [counit_restrict,← quotientRegular_trace,label _ _ ha,
        kernel_propagates X μ w _ (quotientRegular_mem X)]
      exact congrArg (fun n : ℕ => counit (R := ℂ) a * (n : ℂ))
        (Module.finBasis ℂ (E)).equivFun.finrank_eq.symm
    intro a ha
    apply (quotient_leg ℂ X a).mpr
    intro f
    have z := scalar_of_regular (h.map (Q)) (quotient_involutive X) t
      (Submodule.mem_map_of_mem (f := (Q).toLinearMap) (h a ha f))
    change (Q) _ = algebraMap ℂ (E) (counit (R := ℂ) (restrict ℂ (S) (leg f a))) at z
    rwa [counit_restrict,leg_counit] at z
  intro hv
  obtain ⟨v,hv',e⟩ := h.exists_normalized nz
  have z := label X v hv'
  have r : X.ρ v = 1 := LinearMap.ext fun x => by
    rw [leftKernel.acts (M := X) (hv hv'),e,one_smul]; rfl
  rw [e,one_mul,r,LinearMap.trace_one] at z
  exact z.symm

end CatLib.HopfImage
