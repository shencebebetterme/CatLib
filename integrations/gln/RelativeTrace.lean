/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:30:38 +08:00
-/
import integrations.gln.RelativeCocycles

/-! # The alternating trace on the generic fiber

The row-basis calculation follows the matrix calculation in
AnabelianGeometry/Foundations/EtaleCohomology/Pushforward/Cocycles.lean
of constantterm/gln (Apache 2.0, see LICENSES/gln).
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
open GenericPurity
open Module Matrix
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 45000
open PushforwardCocycleRestriction PushforwardTraceFormula
variable {B : Type} [CommRing B] [IsDomain B]
    {G U : Type} [Group G] [Group U] [TopologicalSpace G] [TopologicalSpace U]
local notation "Γ" => FractionFieldGaloisGroup B
variable {V k : Type} [Field k] [Finite k] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
local notation "E₀" => PadicAlgCl ℓ
local notation "I₀" => Fin (finrank ℂ V)

def Determined (R : LadicGaloisSystem ℓ B) (H J : Set Γ) : Prop :=
  ∃ T : Finset Γ, ∀ z ∈ ContinuousRowCocycles R H J, (∀ g ∈ T, z g = 0) → z = 0

theorem Determined.finite {R : LadicGaloisSystem ℓ B} {H J : Set Γ} (h : Determined R H J) :
    FiniteDimensional E₀ (CocycleSubmodule₃ R H J) := by
  obtain ⟨T,m⟩ := h
  let j : CocycleSubmodule₃ R H J →ₗ[E₀] (T → Fin R.d → E₀) :=
    ⟨⟨fun c p => c.val p.val, fun _ _ => rfl⟩,fun _ _ => rfl⟩
  apply Module.Finite.of_injective j
  exact (injective_iff_map_eq_zero j).mpr fun c e =>
    Subtype.ext (m _ c.property fun x hx => congrFun e ⟨x,hx⟩)

def Represents (R : LadicGaloisSystem ℓ B) (H J : Set Γ) (g : Γ) (y : E₀) : Prop :=
  ∃ (m : ℕ) (r : Fin m → Γ → Fin R.d → E₀), LinearIndependent E₀ r ∧
    (Submodule.span E₀ (Set.range r) : Set (Γ → Fin R.d → E₀)) =
      ContinuousRowCocycles R H J ∧
    ∃ T : Matrix (Fin m) (Fin m) E₀, (∀ i, cj R g (r i) = ∑ j, T i j • r j) ∧
      (M R g⁻¹).trace - T.trace = y

theorem Represents.of_trace {R : LadicGaloisSystem ℓ B} {H : Subgroup Γ} [H.Normal]
    {J : Set Γ} (stable : ∀ g, ∀ z ∈ J, g⁻¹*z*g ∈ J)
    [FiniteDimensional E₀ (CocycleSubmodule₃ R H J)] (g : Γ) :
    Represents R H J g ((M R g⁻¹).trace - LinearMap.trace E₀ _ (aZ R H J stable g)) := by
  let d := Module.finBasis E₀ (CocycleSubmodule₃ R H J)
  refine ⟨_,fun i => (d i).val,d.linearIndependent.map' (CocycleSubmodule₃ R H J).subtype
    (by simp),?_,(LinearMap.toMatrix d d (aZ R H J stable g))ᵀ,?_,?_⟩
  · rw [show (fun i => (d i).val) = (CocycleSubmodule₃ R H J).subtype ∘ d from rfl,
      Set.range_comp,← Submodule.map_span,d.span_eq,Submodule.map_subtype_top]
    rfl
  · intro i
    have h := congrArg Subtype.val (d.sum_repr (aZ R H J stable g (d i)))
    simp only [AddSubmonoidClass.coe_finsetSum,SetLike.val_smul] at h
    simp only [transpose_apply,LinearMap.toMatrix_apply]
    exact h.symm
  rw [trace_transpose,← LinearMap.trace_eq_matrix_trace]

namespace RowMap

variable {H : Subgroup (FractionFieldGaloisGroup B)} {J : Set (FractionFieldGaloisGroup B)}
    {i : G →* U} (F : RowMap H J i)
    {ρ : Representation ℂ U V} (c : PlaceContinuous κ.toRingHom ρ)

local notation "β₀" => External.Companion.pull ρ i
local notation "Z₀" => adicCocycles κ.toRingHom (External.Companion.pull ρ i)

theorem finite_cycles (h : Determined (F.system c) H J) : FiniteDimensional ℂ Z₀ := by
  have := h.finite
  exact Module.Finite.of_injective (F.liftMap c) (F.lift_injective c)

variable [CompactSpace H] [T2Space G] [CompactSpace G] [T2Space U] [IsTopologicalGroup U]
    [H.Normal] (N : NormalInclusion i) (stable : ∀ g, ∀ z ∈ J, g⁻¹*z*g ∈ J)

theorem intertwine (g : Γ) (z : Z₀) :
    F.equiv c ((N.coefficients ρ).z1 κ.toRingHom (F.t g) z) =
      aZ (F.system c) H J stable g (F.equiv c z) := by
  apply F.ext c
  intro x
  let y : H := ⟨g⁻¹*x.val*g,Subgroup.Normal.conj_mem' inferInstance x.val x.property g⟩
  have e : F.s y = N.action (F.t g)⁻¹ (F.s x) := by
    apply N.injective
    rw [N.conjugate,← F.commute,← F.commute,inv_inv]
    change F.t (g⁻¹*x.val*g) = _
    rw [map_mul,map_mul,map_inv]
  rw [equiv_eval,CoefficientAction.z1_apply,NormalInclusion.coefficients_act,← e]
  change _ = (F.equiv c z).val y.val ᵥ* M (F.system c) g⁻¹
  rw [F.equiv_eval c z y]
  exact (row_action (ρ := pull ρ F.t) (κ := κ) (c.comp F.cont) g _).symm

include stable in
theorem represents (h : Determined (F.system c) H J) (g : Γ) :
    Represents (F.system c) H J g
      (κ (character (N.coefficients ρ).h0 (F.t g) -
        character ((N.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp N.continuous)) (F.t g))) := by
  have := h.finite
  have := F.finite_cycles c h
  have e := Represents.of_trace (R := F.system c) (H := H) stable g
  have t := trace_semilinear (V := Z₀) (W := F.RowSpace c) κ (F.equiv c)
    ((N.coefficients ρ).z1 κ.toRingHom (F.t g)) (aZ (F.system c) H J stable g)
    (F.intertwine c N stable g)
  rw [t,show (M (F.system c) g⁻¹).trace = κ (character ρ (F.t g)) from
    row_trace (ρ := pull ρ F.t) (κ := κ) (c.comp F.cont) g,← map_sub] at e
  unfold character at e ⊢
  rwa [(N.coefficients ρ).alternating_trace (κ := κ.toRingHom) (c.comp N.continuous)] at e

include stable in
theorem inert (g : Γ) (e : (F.system c).ρ g = 1)
    (h : ∀ r ∈ ContinuousRowCocycles (F.system c) H J, cj (F.system c) g r = r) :
    (N.coefficients ρ).h0 (F.t g) = 1 ∧
      (N.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp N.continuous) (F.t g) = 1 := by
  have eq : ρ (F.t g) = 1 :=
    (row_one (ρ := pull ρ F.t) (κ := κ) (c.comp F.cont) g).mp e
  constructor
  · exact LinearMap.ext fun v => Subtype.ext (DFunLike.congr_fun eq v.val)
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := adicCocycles.onto x
  have u : (N.coefficients ρ).z1 κ.toRingHom (F.t g) z = z := by
    apply (F.equiv c).injective
    rw [F.intertwine c N stable]
    exact Subtype.ext (h _ (F.equiv c z).property)
  rw [CoefficientAction.h1_class,u]
  rfl

end RowMap
end Relative
end CatLib.Frobenius.Gln
