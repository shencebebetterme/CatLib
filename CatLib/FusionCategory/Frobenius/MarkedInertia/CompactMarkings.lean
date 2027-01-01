/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:02:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.RealizedLevels
public import CatLib.FusionCategory.Frobenius.QuasiRigid.LocalRigidity
public import CatLib.FusionCategory.Frobenius.ConfigurationTwists

/-! # Closed conjugacy tests on profinite images
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Images ColoredBraid Sphere
variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
    [T2Space B] [TotallyDisconnectedSpace B] {S : Set B} {x y : B}

theorem closed_test (cl : IsClosed S)
    (h : ∀ N : OpenNormalSubgroup B, ∃ y ∈ S, Images.project N x = Images.project N y) : x ∈ S := by
  by_contra e
  obtain ⟨N,s⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (cl.isOpen_compl.preimage (continuous_const.mul continuous_id : Continuous (fun y : B => x*y)))
    (show x*1 ∈ Sᶜ from by rw [mul_one]; exact e)
  obtain ⟨y,m,t⟩ := h N
  have u : x * (x⁻¹ * y) ∈ Sᶜ := s (QuotientGroup.eq.mp t)
  rw [mul_inv_cancel_left] at u
  exact u m

theorem compact_conj (cl : IsCompact S)
    (h : ∀ N : OpenNormalSubgroup B, ∃ y ∈ S, IsConj (Images.project N y) (Images.project N x)) :
    ∃ y ∈ S, IsConj y x := by
  let f : B × B → B := fun z => z.1 * z.2 * z.1⁻¹
  have c : Continuous f := by unfold f; fun_prop
  have m : x ∈ f '' (univ ×ˢ S) := by
    apply closed_test ((isCompact_univ.prod cl).image c).isClosed
    intro N
    obtain ⟨y,hy,t⟩ := h N
    obtain ⟨b,e⟩ := isConj_iff.mp t
    obtain ⟨a,rfl⟩ := projects N b
    exact ⟨_,⟨(a,y),⟨mem_univ _,hy⟩,rfl⟩,by
      change Images.project N x = Images.project N (a*y*a⁻¹)
      rw [map_mul,map_mul,map_inv,e]⟩
  obtain ⟨⟨b,y⟩,⟨_,hy⟩,e⟩ := m
  exact ⟨y,hy,isConj_iff.mpr ⟨b,e⟩⟩

theorem profinite_conj (h : ∀ N : OpenNormalSubgroup B, IsConj (Images.project N y) (Images.project N x)) :
    IsConj y x := by
  obtain ⟨z,m,e⟩ := compact_conj (S := {y}) (x := x) isCompact_singleton
    fun N => ⟨_,rfl,h N⟩
  rw [show z = y from m] at e
  exact e


variable {ι : Type*} {n : ℕ} {w : Fin n → ι} (q : stabilizer w →* B)

theorem covered_limit
    (h : ∀ N : OpenNormalSubgroup B, ∃ b ∈ twists (stabilizer w), ∃ r : ℕ,
      IsConj (Images.project N (q b) ^ r) (Images.project N x)) :
    Covered (q '' twists (stabilizer w)) x := by
  obtain ⟨R,fin,inc,rep⟩ := finite_twist_classes w
  let S := ⋃ a ∈ R, closure (Subgroup.zpowers (q a) : Set B)
  have cl : IsCompact S := fin.isCompact_biUnion fun _ _ => isClosed_closure.isCompact
  have u (N : OpenNormalSubgroup B) : ∃ y ∈ S, IsConj (Images.project N y) (Images.project N x) := by
    obtain ⟨b,m,r,h⟩ := h N
    obtain ⟨a,v,g,e⟩ := rep b m
    have c : IsConj a b := isConj_iff.mpr ⟨g,e.symm⟩
    refine ⟨q a ^ r,mem_biUnion v (subset_closure (Subgroup.npow_mem_zpowers _ _)),?_⟩
    rw [map_pow]
    exact (IsConj.pow r ((Images.project N).map_isConj (q.map_isConj c))).trans h
  obtain ⟨y,m,t⟩ := compact_conj cl u
  obtain ⟨a,v,z⟩ := mem_iUnion₂.mp m
  obtain ⟨b,rfl⟩ := isConj_iff.mp t
  refine .inr ⟨_,⟨a,inc v,rfl⟩,b,?_⟩
  have cont : Continuous (MulAut.conj b : B → B) :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine closure_mono ?_ (image_closure_subset_closure_image cont ⟨y,z,rfl⟩)
  rintro _ ⟨a,h,rfl⟩
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  exact Subgroup.mem_zpowers_iff.mpr ⟨m,(map_zpow (MulAut.conj b) _ _).symm⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
