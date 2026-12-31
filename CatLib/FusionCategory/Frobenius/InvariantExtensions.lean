/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:11:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeWeights

/-! # Splitting a continuous arithmetic cocycle on the geometric group

Restriction of an arithmetic class is invariant. Once the class vanishes,
a strict bound on the coefficient space allows the primitive to be
chosen compatibly with one further element.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Weights
open Module LinearMap
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open adicCocycles groupCohomology

variable {A B V L : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B] [AddCommGroup V] [Module ℂ V]
  [NormedField L] {κ : ℂ →+* L} {i : B →* A} {ρ : Representation ℂ A V}


def restriction (N : NormalInclusion i) (z : adicCocycles κ ρ) :
    adicCocycles κ (pull ρ i) :=
  ⟨⟨fun g => eval (i g) z,(mem_cocycles₁_iff _).mpr
    fun g h => by rw [map_mul i]; exact law z (i g) (i h)⟩,(adicCocycles.continuous z).comp N.continuous⟩

variable (N : NormalInclusion i) (c : PlaceContinuous κ ρ) (z : adicCocycles κ ρ)

omit [T2Space A] [IsTopologicalGroup A] [CompactSpace B] in
theorem conjugate_eval (a : A) (b : B) :
    ρ a (eval (i (N.action a⁻¹ b)) z) =
      ρ (i b) (eval a z) - eval a z + eval (i b) z := by
  have m := law z a (i (N.action a⁻¹ b))
  rw [show a * i (N.action a⁻¹ b) = i b * a by
    rw [N.conjugate,inv_inv,mul_assoc,← mul_assoc a,← mul_assoc,mul_inv_cancel,one_mul],
    law] at m
  rw [← add_sub_cancel_right (ρ a _) (eval a z),← m]
  abel

theorem invariant (a : A) :
    (N.coefficients ρ).h1 (c.comp N.continuous) a
      (mkClass κ _ (restriction N z)) = mkClass κ _ (restriction N z) := by
  rw [CoefficientAction.h1_class]
  have e : (N.coefficients ρ).z1 κ a (restriction N z) =
      delta (α := pull ρ i) (c.comp N.continuous) (eval a z) + restriction N z := by
    apply adicCocycles.ext
    intro b
    exact conjugate_eval N z a b
  rw [e,map_add,(exact_class (α := pull ρ i) (c.comp N.continuous) _).mpr ⟨_,rfl⟩,zero_add]

def Vanish (N : NormalInclusion i) (κ : ℂ →+* L) (t : A) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {σ : Representation ℂ A W} (s : PlaceContinuous κ σ), Upper σ t →
    ∀ x : adicH1 κ (pull σ i),
      (∀ g, (N.coefficients σ).h1 (s.comp N.continuous) g x = x) → x = 0

variable [FiniteDimensional ℂ V] {N} {t a : A}

include c in
theorem Vanish.primitive (v : Vanish N κ t) (b : Upper ρ t) :
    ∃ u : V, ∀ g, ρ (i g) u - u = eval (i g) z :=
  (class_zero (restriction N z)).mp (v c b _ (invariant N c z))

omit [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A] in
theorem Below.fixed (b : Below ρ a) (u : V) (h : ρ a u = u) : u = 0 := by
  by_contra ne
  have e := b 1 ((root_iff _ _).mpr (eigenvalue_of_vector
    (v := u) ⟨End.mem_eigenspace_iff.mpr (by rw [h,one_smul]),ne⟩))
  simp at e

include c in
theorem Vanish.simultaneous (v : Vanish N κ t) (b : Upper ρ t) (p : Below ρ a) :
    ∃ u : V, (∀ g, ρ (i g) u - u = eval (i g) z) ∧ ρ a u - u = eval a z := by
  obtain ⟨u,hu⟩ := v.primitive c z b
  let w := z - delta c u
  have e (g : B) : eval (i g) w = 0 := by
    change eval (i g) z - (ρ (i g) u - u) = 0
    rw [hu,sub_self]
  have m : eval a w ∈ (pull ρ i).invariants := by
    intro g
    have h := conjugate_eval N w a g
    rw [e,e,map_zero,add_zero] at h
    exact sub_eq_zero.mp h.symm
  let D := (N.coefficients ρ).h0 a - 1
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply Subtype.ext
    exact p.fixed x.val (congrArg Subtype.val (sub_eq_zero.mp hx))
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj ⟨_,m⟩
  refine ⟨u+x.val,fun g => ?_,?_⟩
  · rw [map_add,show ρ (i g) x.val = x.val from x.property g,← hu]
    abel
  have k : ρ a x.val - x.val = eval a z - (ρ a u - u) := congrArg Subtype.val hx
  rw [map_add,add_sub_add_comm,k,add_sub_cancel]

end CatLib.Frobenius.External.Companion.Weights
