/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:40:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralCoordinates
public import CatLib.FusionCategory.Frobenius.ProjectiveModel
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! # Descent from a stable spanning group to a projective integral model

Use the finitely many integral coordinates of a generating set to
choose a number field. The span over its ring of integers embeds in a
finite free module, and remains embedded after complex base change.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open NumberField Constituent TensorProduct Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V] [Finite ι]

private theorem model_of_coordinates (ρ : Representation ℂ G V) (K : Type)
    [Field K] [NumberField K] [Algebra K ℂ] [Algebra (𝓞 K) ℂ] [IsScalarTower (𝓞 K) K ℂ]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) ℂ V] (e : V ≃ₗ[ℂ] (ι → ℂ))
    (L : Submodule (𝓞 K) V) (fg : L.FG) (full : Submodule.span ℂ (L : Set V) = ⊤)
    (h : ∀ g x, x ∈ L → ρ g x ∈ L)
    (int : ∀ x ∈ L, e x ∈ LinearMap.range ((Algebra.linearMap (𝓞 K) ℂ).compLeft ι)) :
    IntegralModel ρ := by
  let i := (Algebra.linearMap (𝓞 K) ℂ).compLeft ι
  have hi : Function.Injective i := by
    intro x y eq
    ext j
    have h' : algebraMap (𝓞 K) ℂ (x j) = algebraMap (𝓞 K) ℂ (y j) := congrFun eq j
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K ℂ,IsScalarTower.algebraMap_apply (𝓞 K) K ℂ] at h'
    exact (algebraMap K ℂ).injective h'
  choose u hu using fun x : L => int x.val x.property
  change ∀ x : L, i (u x) = e x.val at hu
  let f : L →ₗ[𝓞 K] (ι → 𝓞 K) := {
    toFun := u
    map_add' := fun x y => hi (by rw [hu,map_add,hu,hu,Submodule.coe_add,map_add])
    map_smul' := fun a x => hi (by
      rw [hu,RingHom.id_apply,map_smul,hu,Submodule.coe_smul]
      exact e.map_smul_of_tower a x.val) }
  have hf : Function.Injective f := fun x y eq => Subtype.ext (e.injective
    ((hu x).symm.trans ((congrArg i eq).trans (hu y))))
  have : Module.IsTorsionFree (𝓞 K) ℂ := Module.IsTorsionFree.trans K
  have : Module.IsTorsionFree (𝓞 K) V := Module.IsTorsionFree.trans ℂ
  have : Module.Finite (𝓞 K) L := Module.Finite.iff_fg.mpr fg
  have := Module.finitePresentation_of_finite (𝓞 K) L
  have proj : Module.Projective (𝓞 K) L := Module.Flat.projective_of_finitePresentation
  have ibc : IsBaseChange ℂ i := (IsBaseChange.linearMap (𝓞 K) ℂ).finitePow ι
  let F := e.symm.toLinearMap.comp (ibc.equiv.toLinearMap.comp (f.baseChange ℂ))
  have inj : Function.Injective F := e.symm.injective.comp (ibc.equiv.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap f hf))
  have val (c : ℂ) (x : L) : F (c ⊗ₜ[𝓞 K] x) = c • x.val := by
    change e.symm (ibc.equiv (c ⊗ₜ[𝓞 K] u x)) = _
    rw [ibc.equiv_tmul,hu,map_smul,e.symm_apply_apply]
  have sur : Function.Surjective F := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← full]
    exact Submodule.span_le.mpr fun x hx =>
      ⟨1 ⊗ₜ[𝓞 K] (⟨x,hx⟩ : L),(val 1 _).trans (one_smul ℂ x)⟩
  let σ : Representation (𝓞 K) G L := {
    toFun := fun g => ((ρ g).restrictScalars (𝓞 K)).restrict (fun {v} hv => h g v hv)
    map_one' := LinearMap.ext fun x => Subtype.ext (show ρ 1 x.val = x.val by rw [map_one,End.one_apply])
    map_mul' := fun g k => LinearMap.ext fun x => Subtype.ext
      (show ρ (g*k) x.val = ρ g (ρ k x.val) by rw [map_mul,End.mul_apply]) }
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,L,
    inferInstance,inferInstance,inferInstance,proj,σ,LinearEquiv.ofBijective F ⟨inj,sur⟩,?_⟩
  intro g c x
  change ρ g (F _) = F _
  rw [val,val,map_smul]
  rfl

theorem integralModel_of_stableSpan [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}
    (irr : ρ.IsIrreducible) (h : StableSpan ρ) : IntegralModel ρ := by
  obtain ⟨J,fin,e,L,fg,full,a,integral⟩ := h.integral_coordinates irr
  obtain ⟨s,hs⟩ := fg
  let c (p : s × J) := e p.1.val p.2
  have ic (p : s × J) : IsIntegral ℤ (c p) := by
    apply integral
    rw [← hs]
    exact Submodule.subset_span p.1.property
  let r := Set.range c
  let := (Set.finite_range c).to_subtype
  let K := IntermediateField.adjoin ℚ r
  let fd : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨p,rfl⟩
    exact (ic p).tower_top)
  let : NumberField K := { to_finiteDimensional := fd }
  let : Algebra (𝓞 K) ℂ := ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)).toAlgebra
  let : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module (𝓞 K) V := Module.compHom V (algebraMap (𝓞 K) ℂ)
  let : IsScalarTower (𝓞 K) ℂ V := IsScalarTower.of_compHom (𝓞 K) ℂ V
  let N := Submodule.span (𝓞 K) (s : Set V)
  have inc : L ≤ N.restrictScalars ℤ := by
    rw [← hs]
    exact Submodule.span_le.mpr Submodule.subset_span
  have orig : N = Submodule.span (𝓞 K) (L : Set V) := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr inc)
    rw [← hs]
    exact Submodule.subset_span
  apply model_of_coordinates ρ K e N (Submodule.fg_span s.finite_toSet)
    (top_unique (full.ge.trans (Submodule.span_mono inc)))
  · rw [orig]
    exact fun g => stable_extend (a g)
  let i := (Algebra.linearMap (𝓞 K) ℂ).compLeft J
  change N ≤ (LinearMap.range i).comap (e.toLinearMap.restrictScalars (𝓞 K))
  apply Submodule.span_le.mpr
  intro v hv
  let b (j : J) : K := ⟨e v j,IntermediateField.subset_adjoin _ _ ⟨(⟨v,hv⟩,j),rfl⟩⟩
  have ib (j : J) : IsIntegral ℤ (b j) :=
    (isIntegral_algebraMap_iff (A := K) (B := ℂ)).mp (ic (⟨v,hv⟩,j))
  exact ⟨fun j => ⟨b j,ib j⟩,rfl⟩

theorem integralModel_iff_stableSpan [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}
    (irr : ρ.IsIrreducible) : IntegralModel ρ ↔ StableSpan ρ :=
  ⟨IntegralModel.stableSpan,integralModel_of_stableSpan irr⟩

end CatLib.Frobenius.External
