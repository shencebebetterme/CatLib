/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:20:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArithmeticKernel
public import CatLib.FusionCategory.Frobenius.FiniteSpan

/-! # Detecting geometric cosets through an arithmetic quotient

In addition to the coset test, impose a congruence on the degree
that kills every element of the finite arithmetic quotient. Correct
a lift by any Frobenius of the same degree. This preserves the
desired coset and moves the lift to the geometric group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set

variable {A Q G : Type} [Group A] [Group Q] [Group G] [TopologicalSpace A] [TopologicalSpace Q]

theorem quotient_up {f : A →* Q} (c : Continuous f) (u : Function.Surjective f)
    (N : OpenNormalSubgroup Q) :
    ∃ M : OpenNormalSubgroup A, ∀ {B : Type} [Group B] (v : B →* A), FullMod M v →
      FullMod N (f.comp v) := by
  refine ⟨⟨⟨N.toSubgroup.comap f,N.isOpen.preimage c⟩,inferInstance⟩,?_⟩
  intro B _ v full x
  obtain ⟨y,rfl⟩ := u x
  obtain ⟨z,m⟩ := full y
  refine ⟨z,?_⟩
  change f (y⁻¹ * v z) ∈ N at m
  rwa [map_mul,map_inv] at m

theorem degree_mod (F : Type) [Group F] [Finite F] :
    ∃ D : OpenNormalSubgroup ProInt, ∀ n : ℕ, frobenius^n ∈ D → ∀ a : F, a^n = 1 := by
  let : TopologicalSpace F := ⊥
  let : DiscreteTopology F := ⟨rfl⟩
  obtain ⟨p,e⟩ := extend_compact (zpowersHom _ (_root_.id : F → F))
  have k : p frobenius = (_root_.id : F → F) := (e _).trans (zpow_one _)
  refine ⟨⟨⟨p.toMonoidHom.ker,(isOpen_discrete ({1} : Set (F → F))).preimage
    p.continuous⟩,inferInstance⟩,?_⟩
  intro n m a
  change p (frobenius ^ n) = 1 at m
  rw [map_pow,k] at m
  exact congrFun m a

theorem NormalInclusion.degree_test {B : Type} [Group B] [TopologicalSpace B]
    [CompactSpace B] {j : B →* A} [CompactSpace A] [TotallyDisconnectedSpace A] [T2Space A]
    [IsTopologicalGroup A] (N : NormalInclusion j)
    (d : A →* ProInt) (c : Continuous d) (deg : ∀ b, d (j b) = 1)
    (M : OpenNormalSubgroup B) :
    ∃ L : OpenNormalSubgroup A, ∀ (x : B) (b a : A) (n : ℕ),
      (j x)⁻¹ * b ∈ L → d b = frobenius ^ n →
      ∀ y : B, j y = b * (a^n)⁻¹ → x⁻¹ * y ∈ M := by
  obtain ⟨W,o,e⟩ := (N.continuous.isClosedEmbedding
    N.injective).isInducing.isOpen_iff.mp M.isOpen
  have one : 1 ∈ W := by
    rw [← map_one j]
    exact (show 1 ∈ j ⁻¹' W from e.symm ▸ M.one_mem)
  obtain ⟨H,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o one
  obtain ⟨D,kill⟩ := degree_mod (A ⧸ H.toSubgroup)
  let L : OpenNormalSubgroup A :=
    ⟨⟨D.toSubgroup.comap d,D.isOpen.preimage c⟩,inferInstance⟩
  refine ⟨H ⊓ L,?_⟩
  intro x b a n m degree y hy
  have deg' : d ((j x)⁻¹ * b) ∈ D := m.2
  rw [map_mul,map_inv,deg x,inv_one,one_mul,degree] at deg'
  have u : a^n ∈ H.toSubgroup := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' H.toSubgroup (a^n) = 1
    rw [map_pow]
    exact kill n deg' _
  change x⁻¹ * y ∈ (M.toOpenSubgroup : Set B)
  rw [← e,mem_preimage,map_mul,map_inv,hy,← mul_assoc]
  exact sub (H.toSubgroup.mul_mem m.1 (H.toSubgroup.inv_mem u))

namespace ArithmeticAction
variable {φ : Q ≃ₜ* Q} (U : ArithmeticAction φ)

theorem embed_left {y : U.Total} (h : U.right y = 1) : U.embed (U.left y) = y :=
  U.coords.injective (Prod.ext rfl h.symm)

theorem geometric_map {v : G →* U.Total} (K : Subgroup G)
    (h : ∀ g ∈ K, U.right (v g) = 1) :
    ∃ s : K →* Q, ∀ g, v g.val = U.embed (s g) := by
  let s : K →* Q := {
    toFun := fun g => U.left (v g.val)
    map_one' := by rw [Subgroup.coe_one,map_one]; rfl
    map_mul' := fun g y => by
      rw [Subgroup.coe_mul,map_mul,U.mul_left,h _ g.property,map_one]
      rfl }
  exact ⟨s,fun g => (U.embed_left (h _ g.property)).symm⟩

variable [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [IsTopologicalGroup Q]

theorem geometric_test (N : OpenNormalSubgroup Q) :
    ∃ M : OpenNormalSubgroup U.Total, ∀ (x : Q) (b a : U.Total) (n : ℕ),
      (U.embed x)⁻¹ * b ∈ M → U.right b = frobenius ^ n →
      ∀ y : Q, U.embed y = b * (a^n)⁻¹ → x⁻¹ * y ∈ N :=
  U.inclusion.degree_test U.right U.continuous_right (fun _ => rfl) N

end ArithmeticAction

end CatLib.Frobenius.External.Companion
