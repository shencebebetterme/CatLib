/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:51:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LeadingBounds

/-! # Spectral bounds on split exact sequences

The horizontal cohomology of an absolute Galois group can be infinite
dimensional. A retraction compatible with Frobenius lets us lift a
single eigenvector of the quotient without any finiteness assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {V W T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup T] [Module ℂ T] {R : ℝ}

def StrictBound (a : End ℂ V) (R : ℝ) : Prop :=
  ∀ {l : ℂ} {x : V}, End.HasEigenvector a l x → ‖l‖ < R

namespace StrictBound

theorem split {f : V →ₗ[ℂ] W} {g : W →ₗ[ℂ] T} {r : W →ₗ[ℂ] V}
    {a : End ℂ V} {b : End ℂ W} {c : End ℂ T}
    (left : ∀ x, r (f x) = x) (onto : Function.Surjective g)
    (exact : ∀ y, g y = 0 ↔ ∃ x, f x = y)
    (i : ∀ x, b (f x) = f (a x)) (p : ∀ y, g (b y) = c (g y))
    (u : ∀ y, a (r y) = r (b y)) :
    StrictBound b R ↔ StrictBound a R ∧ StrictBound c R := by
  have inj : Function.Injective f := Function.LeftInverse.injective left
  have det (y) (e : g y = 0) (k : r y = 0) : y = 0 := by
    obtain ⟨x,rfl⟩ := (exact y).mp e
    rw [left] at k
    rw [k,map_zero]
  constructor
  · intro h
    constructor
    · intro l x e
      apply h (x := f x)
      refine ⟨End.mem_eigenspace_iff.mpr ?_,fun n => e.2 (inj (n.trans (map_zero _).symm))⟩
      rw [i,End.mem_eigenspace_iff.mp e.1,map_smul]
    intro l z e
    obtain ⟨y,rfl⟩ := onto z
    have m : g (y - f (r y)) = g y := by
      rw [map_sub,(exact _).mpr ⟨r y,rfl⟩,sub_zero]
    have n : r (y - f (r y)) = 0 := by rw [map_sub,left,sub_self]
    apply h (x := y - f (r y))
    refine ⟨End.mem_eigenspace_iff.mpr ?_,fun k => e.2 (by rw [← m,k,map_zero])⟩
    apply sub_eq_zero.mp
    apply det
    · rw [map_sub,p,map_smul,m,End.mem_eigenspace_iff.mp e.1,sub_self]
    rw [map_sub,← u,map_smul,n,map_zero,smul_zero,sub_self]
  rintro ⟨s,t⟩ l y e
  by_cases h : g y = 0
  · obtain ⟨x,rfl⟩ := (exact y).mp h
    apply s (x := x)
    refine ⟨End.mem_eigenspace_iff.mpr (inj ?_),fun m => e.2 (by rw [m,map_zero])⟩
    rw [← i,End.mem_eigenspace_iff.mp e.1,map_smul]
  apply t (x := g y)
  refine ⟨End.mem_eigenspace_iff.mpr ?_,h⟩
  rw [← p,End.mem_eigenspace_iff.mp e.1,map_smul]

theorem of_matching [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {a : End ℂ V} {b : End ℂ W}
    (eq : a.charpoly.roots.filter (fun z => R ≤ ‖z‖) =
      b.charpoly.roots.filter (fun z => R ≤ ‖z‖)) (h : StrictBound a R) :
    StrictBound b R := by
  intro l x e
  by_contra! m
  have u : l ∈ b.charpoly.roots.filter (fun z => R ≤ ‖z‖) :=
    Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots b.charpoly_monic.ne_zero).mpr
      ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mp (eigenvalue_of_vector e)),m⟩
  rw [← eq] at u
  have v := (Multiset.mem_filter.mp u).1
  rw [Polynomial.mem_roots a.charpoly_monic.ne_zero,← End.hasEigenvalue_iff_isRoot_charpoly] at v
  obtain ⟨y,hy⟩ := v.exists_hasEigenvector
  exact m.not_gt (h hy)

end StrictBound

end CatLib.Frobenius.External.Companion
