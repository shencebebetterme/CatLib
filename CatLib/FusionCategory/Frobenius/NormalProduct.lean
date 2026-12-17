/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:34:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OperatorExtension
public import CatLib.FusionCategory.Frobenius.NormalRestriction
public import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Integral characters on products of normal subgroups -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open Module
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    (ρ : Representation ℂ G V)

theorem span_sup (H N : Subgroup G) [N.Normal] :
    Submodule.span ℤ (ρ '' (↑(H ⊔ N) : Set G)) =
      Submodule.span ℤ (ρ '' (H : Set G)) * Submodule.span ℤ (ρ '' (N : Set G)) := by
  rw [Submodule.span_mul_span]
  congr 1
  ext X
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    exact Set.mem_mul.mpr ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(map_mul ρ x y).symm⟩
  intro h
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ := Set.mem_mul.mp h
  exact ⟨x*y,Subgroup.mem_sup_of_normal_right.mpr ⟨x,hx,y,hy,rfl⟩,map_mul ρ _ _⟩

variable [FiniteDimensional ℂ V] {ι : Type} [Finite ι]

theorem stableSpan_of_product (K : Subgroup G) [Group.FG K]
    (base : IntegralCharacter (ρ.comp K.subtype))
    (N : ι → Subgroup G) (normal : ∀ i, (N i).Normal) (fg : ∀ i, Group.FG (N i))
    (gen : K ⊔ (⨆ i, N i) = ⊤) (h : ∀ i, IntegralCharacter (ρ.comp (N i).subtype)) : StableSpan ρ := by
  let := Fintype.ofFinite ι
  have image (H : Subgroup G) : ρ '' (H : Set G) = Set.range (ρ.comp H.subtype) := by
    ext X
    exact ⟨fun ⟨g,hg,e⟩ => ⟨⟨g,hg⟩,e⟩,fun ⟨g,e⟩ => ⟨_,g.property,e⟩⟩
  have aux (s : Finset ι) :
      (Submodule.span ℤ (ρ '' (↑(K ⊔ s.sup N) : Set G))).FG := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty,sup_bot_eq,image]
      exact fg_operators _ base
    | @insert i s hi ih =>
      have := normal i
      have := fg i
      rw [Finset.sup_insert,sup_comm (N i),← sup_assoc,span_sup]
      apply ih.mul
      rw [image]
      exact fg_operators _ (h i)
  apply exists_invariant_span_of_fg_operator_span ρ (Module.finBasis ℂ V)
  have e := aux Finset.univ
  rwa [Finset.sup_eq_iSup,show K ⊔ (⨆ i ∈ (Finset.univ : Finset ι), N i) = ⊤ by simpa using gen,
    Subgroup.coe_top,Set.image_univ] at e

theorem stableSpan_of_normal_product (_ss : ρ.IsSemisimpleRepresentation)
    (N : ι → Subgroup G) (normal : ∀ i, (N i).Normal) (fg : ∀ i, Group.FG (N i))
    (gen : (⨆ i, N i) = ⊤) (h : ∀ i, IntegralCharacter (ρ.comp (N i).subtype)) : StableSpan ρ := by
  apply stableSpan_of_product ρ ⊥ _ N normal fg (by rw [gen,sup_top_eq]) h
  intro g
  change IsIntegral ℤ (LinearMap.trace ℂ V (ρ g.val))
  rw [Subgroup.mem_bot.mp g.property,map_one,LinearMap.trace_one]
  exact isIntegral_natCast _

end CatLib.Frobenius.Constituent
