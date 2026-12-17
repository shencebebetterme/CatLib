/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:03:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutInduction
public import CatLib.FusionCategory.Frobenius.PairFactor
public import CatLib.FusionCategory.Frobenius.DiskTests

/-! # Semisimplicity on the groups of consecutive disks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Cuts
open ArtinBraid Intervals Sphere BraidPadding ColoredBraid Boundary
open groupCohomology TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n : ℕ} (r : ℕ) (w : Fin n → I) (a : GroupOn n)


variable {r w} (A : Rep.{0} ℂ (Colored r w))

def Semisimple : Prop :=
  ∀ a S, S ⊆ Finset.Icc 1 n → (pull A (moving r w a S).subtype).ρ.IsSemisimpleRepresentation

variable {A}

theorem Semisimple.lifting (ss : Semisimple A) : Lifting A :=
  fun a S ok _ => Constituent.fixedLift_of_semisimple (ss a S ok)

theorem Semisimple.ordered [FiniteDimensional ℂ A] (ss : Semisimple A) :
    (pull A (orderedMap r w)).ρ.IsSemisimpleRepresentation := by
  have le : moving r w 1 (Finset.Icc 1 n) ≤ (orderedMap r w).range := by
    rw [ordered_range,moving_le]
    intro i _ j _ _
    change endpointPerm n (1 * (between n i j).val * (1 : GroupOn n)⁻¹) = 1
    rw [one_mul,inv_one,mul_one]
    exact (between n i j).property
  have cover : (orderedMap r w).range ≤ moving r w 1 (Finset.Icc 1 n) :=
    (ordered_range r w).le.trans (root r w)
  let q := (orderedMap r w).codRestrict _ fun g => cover ⟨g,rfl⟩
  apply factor_semisimple (ss 1 (Finset.Icc 1 n) le_rfl) q
  rintro ⟨x,hx⟩
  obtain ⟨g,rfl⟩ := le hx
  exact ⟨g,1,by rw [mul_one]; rfl,fun _ => Commute.one_left _⟩

local notation "T" => loop r w a

theorem pair_semisimple [FiniteDimensional ℂ A] (ss : Semisimple A)
    (i j k l : ℕ) (hi : 0 < i) (ij : i < j) (jk : j < k) (kl : k < l) (hl : l ≤ n)
    (f : Ordered r 4 →* Colored r w)
    (h₀ : f (Four.zero r) = T i k) (h₁ : f (Four.one r) = T j l) :
    (pull A f).ρ.IsSemisimpleRepresentation := by
  let S : Finset ℕ := {i,j,k,l}
  have ok : S ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  have mem := (moving_le r w a S _).mp (le_refl (moving r w a S))
  refine Four.semisimple_of_central f _ A.ρ (ss a S ok) ?_ ?_ _ rfl ?_
  · rw [h₀]
    exact mem i (by simp [S]) k (by simp [S]) (by omega)
  · rw [h₁]
    exact mem j (by simp [S]) l (by simp [S]) (by omega)
  rintro _ ⟨x,hx,y,hy,xy,rfl⟩
  rw [h₀,h₁]
  by_cases p : x = i ∧ y = k
  · exact .inl (by rw [p.1,p.2])
  by_cases q : x = j ∧ y = l
  · exact .inr (.inl (by rw [q.1,q.2]))
  have central (u v : ℕ) (hu : u ∈ S) (hv : v ∈ S) (uv : u < v) : Commute (T x y) (T u v) := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx hy hu hv
    by_cases d : y ≤ u
    · exact disjoint_loop r w a xy uv d (by omega)
    by_cases e : v ≤ x
    · exact (disjoint_loop r w a uv xy e (by omega)).symm
    by_cases h : x ≤ u ∧ v ≤ y
    · exact nested_loop r w a xy uv h.1 h.2 (by omega)
    exact (nested_loop r w a uv xy (by omega) (by omega) (by omega)).symm
  exact .inr (.inr ⟨central i k (by simp [S]) (by simp [S]) (by omega),
    central j l (by simp [S]) (by simp [S]) (by omega)⟩)

theorem Semisimple.slices [Fintype I] {K : Type} [Fintype K] (τ : K ≃ I)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ (Colored r w) V) (ss : Semisimple (Rep.of σ.dual)) :
    SliceSemisimple τ σ := by
  let : FiniteDimensional ℂ (Rep.of σ.dual) :=
    inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ V))
  intro p q d e h
  let o := Classical.choice (active_order τ p q d e h)
  obtain ⟨a,i,j,k,hi,ij,jk,kn,z,y⟩ := positions (r := r) τ
    (letters p) (letters q) (letters d) (letters e) h.1 h.2.1 h.2.2.1 h.2.2.2.1 o
  exact pair_semisimple a ss i j k n hi ij jk kn le_rfl _ z y

end CatLib.Frobenius.Disk.Cuts
