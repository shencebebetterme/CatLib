/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:41:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.LocalEigenfunctional

/-! # Large eigenclasses restrict to coboundaries on tame inertia

Only the fixed subspace of the coefficient system needs a weight
bound at the puncture. No bound is imposed on the remaining local spectrum.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

open Module LinearMap adicCocycles
variable {A B V : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {j : B →* A} {ρ : Representation ℂ A V} {I : Subgroup A} {q p ℓ : ℕ} [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {a : A} {t : B} {l : ℂ}

/-- Bound on the inverse Frobenius eigenvalues visible in the local factor. -/
def FixedBound {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ A V) (I : Subgroup A) (f : A) : Prop :=
  ∀ (u : V) (l : ℂ), (∀ y ∈ I, ρ y u = u) → End.HasEigenvector (ρ f) l u → ‖l‖ ≤ 1

namespace NormalInclusion
variable (N : NormalInclusion j) (P : InvariantForm ρ)
variable (z : adicCocycles κ.toRingHom (pull ρ j))

include P

theorem local_weight (hp : ℓ.Coprime p) (c : PlaceContinuous κ.toRingHom ρ)
    (kill : ∀ y ∈ I, Primary p y → ρ y = 1) (gen : TameGenerator p I (j t))
    (st : ∀ y ∈ I, a*y*a⁻¹ ∈ I)
    (err : Primary p (((j t)^q)⁻¹ * (a * j t * a⁻¹)))
    (h : (N.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp N.continuous) a
      (mkClass _ _ z) = l • mkClass _ _ z)
    (ne : ¬ExactAt (α := pull ρ j) z t) (bd : FixedBound ρ I a⁻¹) : ‖(q : ℂ)*l‖ ≤ 1 := by
  obtain ⟨u,mu,n⟩ := local_dual P z c kill gen ne
  let H := (pull ρ I.subtype).invariants
  have mem (x) : x ∈ H ↔ ∀ g ∈ I, ρ g x = x := by
    unfold H
    rw [Representation.mem_invariants]
    exact ⟨fun h g m => h ⟨g,m⟩,fun h g => h _ g.property⟩
  have stable (x) (m : x ∈ H) : ρ a⁻¹ x ∈ H := by
    apply (mem _).mpr
    intro g hg
    have s := (mem x).mp m _ (st _ hg)
    rw [map_mul,map_mul,End.mul_apply,End.mul_apply] at s
    exact (ρ.inv_self_apply a _).symm.trans (congrArg (ρ a⁻¹) s)
  let T : End ℂ H := (ρ a⁻¹).restrict stable - ((q : ℂ)*l) • LinearMap.id
  by_contra bad
  have inj : Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    have e : ρ a⁻¹ x.val - ((q : ℂ)*l) • x.val = 0 := congrArg Subtype.val hx
    by_contra nz
    exact bad (bd _ _ ((mem _).mp x.property) ⟨End.mem_eigenspace_iff.mpr (sub_eq_zero.mp e),
      fun eq => nz (Subtype.ext eq)⟩)
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective inj ⟨u,(mem _).mpr mu⟩
  have e : ρ a⁻¹ y.val - ((q : ℂ)*l) • y.val = u := congrArg Subtype.val hy
  have b := N.local_functional P z hp c kill gen.1 st err h ((mem _).mp y.property)
  apply n
  rw [← e,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,b,sub_self]

theorem large_is_local (hp : ℓ.Coprime p) (c : PlaceContinuous κ.toRingHom ρ)
    (geom : I ≤ j.range) (kill : ∀ y ∈ I, Primary p y → ρ y = 1)
    (gen : ∃ u, TameGenerator p I u) (hq : 1 < q)
    (ev : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp N.continuous) a)
      l (mkClass _ _ z)) (large : middleRadius q ≤ ‖l‖)
    {b : B} {n : ℕ} (hn : 0 < n) {f : A} (e : f = j b * a^n)
    (st : ∀ y ∈ I, f*y*f⁻¹ ∈ I)
    (err : ∀ y ∈ I, Primary p ((y^(q^n))⁻¹ * (f*y*f⁻¹)))
    (bd : FixedBound ρ I f⁻¹) :
    ∃ v : V, ∀ g : B, j g ∈ I → eval g z = ρ (j g) v - v := by
  obtain ⟨t,m⟩ := gen
  obtain ⟨x,rfl⟩ := geom m.1
  apply N.extend_local z hp c geom kill m
  by_contra ne
  have u := N.local_weight P z hp c kill m st (err _ m.1) (l := l^n)
    (by rw [e,map_mul,N.h1_trivial c,one_mul,map_pow]; exact ev.pow_apply n) ne bd
  rw [Nat.cast_pow,← mul_pow,norm_pow] at u
  exact large.not_gt (middleRadius_gt_of_mul_le hq
    ((pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one hn.ne').mp
      (u.trans_eq (one_pow n).symm)))

end NormalInclusion

end CatLib.Frobenius.External.Companion
