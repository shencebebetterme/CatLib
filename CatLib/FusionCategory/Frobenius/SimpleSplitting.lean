/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:35:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UniformAction
public import CatLib.FusionCategory.Frobenius.DualSemisimple

/-! # Semisimplicity on simple multiplicities controls all cut restrictions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {F : I → C} {X Y Z : C} {i d n m : ℕ}

open Boundary FusionCenter
namespace Slots
variable {J : Type*} {D : J → C} (t : BraidingTwist C) (Y : C)

open Representation
open scoped MonoidAlgebra

section
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem by_images {B : Type} [Fintype B] (W : B → Type)
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : Representation ℂ G V) (σ : ∀ i, Representation ℂ G (W i))
    (p : ∀ i, W i →ₗ[ℂ] V)
    (nat : ∀ i g x, p i (σ i g x) = ρ g (p i x))
    (span : ∀ v, ∃ x : ∀ i, W i, ∑ i, p i (x i) = v)
    (ss : ∀ i, IsSemisimpleRepresentation (σ i)) :
    ρ.IsSemisimpleRepresentation := by
  let f (i : B) := IntertwiningMap.equivLinearMapAsModule (σ i) ρ
    ((p i).intertwiningMap_of_isIntertwiningMap (σ i) ρ (nat i))
  apply (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun i => LinearMap.range (f i)) ?_ ?_
  · intro i
    have h := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp (ss i)
    exact IsSemisimpleModule.range _
  · apply top_unique
    intro y _
    obtain ⟨x,hx⟩ := span (ρ.asModuleEquiv y)
    have eq := congrArg ρ.asModuleEquiv.symm hx
    rw [map_sum,LinearEquiv.symm_apply_apply] at eq
    rw [← eq]
    exact Submodule.sum_mem _ fun i _ => (le_iSup (fun j => LinearMap.range (f j)) i)
      ⟨(σ i).asModuleEquiv.symm (x i),rfl⟩

end

variable (X)
theorem all_outputs (H : Subgroup (GroupOn n))
    (ss : ∀ (S : C) [Simple S],
      IsSemisimpleRepresentation ((multiplicities X S n).comp H.subtype)) (Z : C) :
    IsSemisimpleRepresentation ((multiplicities X Z n).comp H.subtype) := by
  obtain ⟨m,s,⟨e⟩⟩ := exists_rep_decomposition ℂ Z
  let P (i : Fin m) := (s i).rep
  let a (i) := biproduct.ι P i ≫ e.inv
  let b (i) := e.hom ≫ biproduct.π P i
  have ht : ∑ i, b i ≫ a i = 𝟙 Z := by
    simp only [a,b,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π P _)]
    rw [← Preadditive.sum_comp,biproduct.total]
    simp
  refine by_images (fun i => P i ⟶ BraidPadding.word X n) _
    (fun i => (multiplicities X (P i) n).comp H.subtype)
    (fun i => Linear.leftComp ℂ _ (b i)) ?_ ?_ (fun i => ss (P i))
  · intro i g x
    exact (Category.assoc (b i) x (BraidPadding.move X g.val)).symm
  · intro v
    refine ⟨fun i => a i ≫ v,?_⟩
    change ∑ i, b i ≫ a i ≫ v = v
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp,ht,Category.id_comp]

variable (C) in
def PureSplitting : Prop :=
  ∀ (X S : C) [Simple S] (n : ℕ),
    IsSemisimpleRepresentation ((multiplicities X S n).comp (endpointPerm n).ker.subtype)

theorem repeated_of_pure (ss : PureSplitting C) : Repeated C t J := by
  intro X Y l
  apply of_plain
  apply plain_split
  intro S n
  exact dual_semisimple (all_outputs X _ (fun S _ => ss X S n) S)

open Sphere
variable (F) (r : ℕ) (w : Fin n → I)
    (σ : Representation ℂ (Colored r w) (𝟙_ C ⟶ word F w))

theorem cuts_of_pure (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (act : ∀ g v, σ (projection r _ g) v = v ≫ coloredMove F w g)
    (ss : PureSplitting C) : Cuts.Semisimple (Rep.of σ.dual) :=
  all_cuts F t ht r w σ act (repeated_splitting t F (repeated_of_pure t ss))

end Slots
end CatLib.Frobenius.Disk
