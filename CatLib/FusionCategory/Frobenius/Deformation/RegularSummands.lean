/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:49:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PolynomialChambers

/-! # The regular representation of the image algebra as a test object
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

open Module Hodge.Weighted Growth.Torus
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W}

open Representation

theorem sub_semisimple (a : π.IsSemisimpleRepresentation)
    (f : V →ₗ[ℂ] W) (j : Injective f)
    (e : ∀ g v, f (ρ g v) = π g (f v)) : ρ.IsSemisimpleRepresentation := by
  let F := IntertwiningMap.equivLinearMapAsModule ρ π
    (f.intertwiningMap_of_isIntertwiningMap ρ π e)
  have := π.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp a
  exact ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mpr
    (IsSemisimpleModule.of_injective F
      (π.asModuleEquiv.symm.injective.comp (j.comp ρ.asModuleEquiv.injective)))

theorem summand_quotient (a : π.IsSemisimpleRepresentation)
    (f : W →ₗ[ℂ] V) (j : Surjective f)
    (e : ∀ g v, f (π g v) = ρ g (f v)) : Summand ρ π := by
  let F := IntertwiningMap.equivLinearMapAsModule π ρ
    (f.intertwiningMap_of_isIntertwiningMap π ρ e)
  have := π.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp a
  have t : Surjective F := ρ.asModuleEquiv.symm.surjective.comp
    (j.comp π.asModuleEquiv.surjective)
  obtain ⟨s,u⟩ := IsSemisimpleModule.lifting_property F t LinearMap.id
  let i := (IntertwiningMap.equivLinearMapAsModule ρ π).symm s
  refine ⟨i.toLinearMap,f,fun v => ?_,i.isIntertwining ρ π,e⟩
  exact congrArg ρ.asModuleEquiv (LinearMap.congr_fun u (ρ.asModuleEquiv.symm v))

def copies (ρ : Representation ℂ G V) (D : Type) : Representation ℂ G (D → V) :=
  bundle (fun _ : D => ρ)

variable {D : Type} [Fintype D]

theorem copies_ss (s : ρ.IsSemisimpleRepresentation) (D : Type) [Fintype D] :
    (copies ρ D).IsSemisimpleRepresentation := bundle_ss (fun _ => s)

theorem copies_summand (h : Summand ρ π) (D : Type) : Summand (copies ρ D) (copies π D) := by
  obtain ⟨i,p,u,k,t⟩ := h
  exact ⟨i.compLeft D,p.compLeft D,fun _ => funext fun _ => u _,
    fun _ _ => funext fun _ => k _ _,fun _ _ => funext fun _ => t _ _⟩

abbrev Image (ρ : Representation ℂ G V) := ρ.asAlgebraHom.range

def word (ρ : Representation ℂ G V) : G →* Image ρ :=
  ρ.codRestrict (Image ρ) fun g => by
    change ρ g ∈ ρ.asAlgebraHom.range.toSubmodule
    rw [image_eq_span_range]
    exact Submodule.subset_span (mem_range_self _)

theorem word_span (ρ : Representation ℂ G V) :
    Submodule.span ℂ (range (word ρ)) = ⊤ := by
  let f := (Image ρ).val.toLinearMap
  apply Submodule.map_injective_of_injective (f := f) (show Injective f from Subtype.val_injective)
  rw [Submodule.map_span,← range_comp]
  change Submodule.span ℂ (range ρ) = _
  rw [← image_eq_span_range,Submodule.map_top]
  exact (Submodule.range_subtype _).symm

def regular (ρ : Representation ℂ G V) : Representation ℂ G (Image ρ) :=
  (Algebra.lmul ℂ (Image ρ)).toMonoidHom.comp (word ρ)

def evaluate (ρ : Representation ℂ G V) (v : V) : Image ρ →ₗ[ℂ] V :=
  (LinearMap.applyₗ v).comp (Image ρ).val.toLinearMap

theorem evaluate_act (g : G) (v : V) (a : Image ρ) :
    evaluate ρ v (regular ρ g a) = ρ g (evaluate ρ v a) := rfl

variable [FiniteDimensional ℂ V]

theorem regular_ss (s : ρ.IsSemisimpleRepresentation) : (regular ρ).IsSemisimpleRepresentation := by
  let b := finBasis ℂ V
  let p := LinearMap.pi fun i => evaluate ρ (b i)
  apply sub_semisimple (copies_ss s (Fin (finrank ℂ V))) p
  · intro a c e
    exact Subtype.ext (b.ext fun i => congrFun e i)
  exact fun g a => funext fun i => evaluate_act _ _ _

theorem regular_summand (s : ρ.IsSemisimpleRepresentation) :
    Summand ρ (copies (regular ρ) (Fin (finrank ℂ V))) := by
  let b := finBasis ℂ V
  let f : (Fin (finrank ℂ V) → Image ρ) →ₗ[ℂ] V :=
    ∑ i, (evaluate ρ (b i)).comp (LinearMap.proj i)
  apply summand_quotient (copies_ss (regular_ss s) _) f
  · intro v
    refine ⟨fun i => b.repr v i • 1,?_⟩
    simp only [f,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_smul]
    exact b.sum_repr _
  intro g x
  simp only [f,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => evaluate_act _ _ _)
end CatLib.Frobenius.Deformation
