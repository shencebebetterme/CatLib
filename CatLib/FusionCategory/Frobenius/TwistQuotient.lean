/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:25:52 +08:00
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-! # The local coboundary condition and the twist quotient

Algebraic step at the end of §4.4 of Hexagon 2612.01644v2. A cocycle
which is a coboundary on each boundary generator separately descends
through the normal closure of their specified powers, provided those
powers act trivially. The local primitives need not agree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TwistQuotient
open groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] {A : Rep.{u} k G}

theorem power (b : cocycles₁ A) (g : G) (x : A) (h : b g = A.ρ g x - x) (r : ℕ) :
    b (g ^ r) = A.ρ (g ^ r) x - x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, (mem_cocycles₁_iff b).mp b.2, ih, h, map_sub, map_mul, Module.End.mul_apply]
    abel

/-- Kernel for the affine action. Both the linear and translation
parts have to vanish in their respective senses. -/
def kernel (b : cocycles₁ A) : Subgroup G where
  carrier := {g | A.ρ g = 1 ∧ b g = 0}
  one_mem' := ⟨map_one _, cocycles₁_map_one b⟩
  mul_mem' := by
    rintro g h ⟨hg, eg⟩ ⟨hh, eh⟩
    exact ⟨by rw [map_mul, hg, hh, mul_one],
      by rw [(mem_cocycles₁_iff b).mp b.2, eh, eg, map_zero, zero_add]⟩
  inv_mem' := by
    rintro g ⟨hg, eg⟩
    have hh := cocycles₁_map_inv b g
    rw [hg, Module.End.one_apply, eg, neg_zero] at hh
    exact ⟨by rw [← one_mul (A.ρ _), ← hg, ← map_mul, mul_inv_cancel, map_one, hg], hh⟩

instance (b : cocycles₁ A) : (kernel b).Normal where
  conj_mem := by
    rintro n ⟨hn, en⟩ g
    constructor
    · rw [map_mul, map_mul, hn, mul_one, ← map_mul, mul_inv_cancel, map_one]
    · rw [(mem_cocycles₁_iff b).mp b.2, (mem_cocycles₁_iff b).mp b.2 g n, map_mul,
        hn, mul_one, cocycles₁_map_inv, en, map_zero, zero_add, neg_add_cancel]

/-- Normal subgroup imposing the torsion relations of the chosen twists
and rotations. The exponent can depend on the generator. -/
def relations (S : Set G) (r : G → ℕ) : Subgroup G :=
  Subgroup.normalClosure ((fun g ↦ g ^ r g) '' S)

instance (S : Set G) (r : G → ℕ) : (relations S r).Normal := by
  unfold relations
  infer_instance

theorem relations_le (S : Set G) (r : G → ℕ) (b : cocycles₁ A)
    (triv : ∀ g ∈ S, A.ρ (g ^ r g) = 1)
    (boundary : ∀ g ∈ S, ∃ x : A, b g = A.ρ g x - x) :
    relations S r ≤ kernel b := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨x, hx⟩ := boundary g hg
  exact ⟨triv g hg, by rw [power b g x hx, triv g hg, Module.End.one_apply, sub_self]⟩

/-- The rigidity calculation can be made on a larger coefficient module.
In the application the smaller summand is the trace-free endomorphism
module of one irreducible constituent. -/
theorem summand {E W : Rep.{u} k G} (i : E →ₗ[k] W) (p : W →ₗ[k] E)
    (hi : ∀ g x, i (E.ρ g x) = W.ρ g (i x))
    (hp : ∀ g y, p (W.ρ g y) = E.ρ g (p y)) (split : ∀ x, p (i x) = x)
    (rigid : Subsingleton (H1 W)) : Subsingleton (H1 E) := by
  have trivial (x : H1 E) : x = 0 := by
    refine H1_induction_on x fun b ↦ ?_
    let c : cocycles₁ W := ⟨fun g ↦ i (b g), (mem_cocycles₁_iff _).mpr fun g h ↦ by
      rw [(mem_cocycles₁_iff b).mp b.2, map_add, hi]⟩
    obtain ⟨y, hy⟩ := (H1π_eq_zero_iff c).mp (rigid.elim _ 0)
    refine (H1π_eq_zero_iff b).mpr ⟨p y, ?_⟩
    funext g
    have h : W.ρ g y - y = i (b g) := congrFun hy g
    change E.ρ g (p y) - p y = b g
    rw [← hp, ← map_sub, h, split]
  exact ⟨fun x y ↦ (trivial x).trans (trivial y).symm⟩

section Descent
variable {N : Subgroup G} [N.Normal] (E : Rep.{u} k (G ⧸ N))

abbrev inflate : Rep.{u} k G := Rep.of (E.ρ.comp (QuotientGroup.mk' N))

theorem descend (b : cocycles₁ (inflate E)) (h : N ≤ kernel b) :
    ∃ a : cocycles₁ E, ∀ g : G, a (g : G ⧸ N) = b g := by
  have const (g y : G) (e : (g : G ⧸ N) = y) : b g = b y := by
    obtain ⟨h₁, h₂⟩ := h (QuotientGroup.eq_iff_div_mem.mp e)
    rw [← div_mul_cancel g y, (mem_cocycles₁_iff b).mp b.2, h₁, h₂, Module.End.one_apply, add_zero]
  choose s hs using (QuotientGroup.mk_surjective (s := N))
  let a : G ⧸ N → E := fun g ↦ b (s g)
  have ha (g : G) : a g = b g := const _ _ (hs _)
  refine ⟨⟨a, (mem_cocycles₁_iff _).mpr ?_⟩, ha⟩
  intro g y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
  change a ((x * z : G) : G ⧸ N) = E.ρ (x : G ⧸ N) (a z) + a x
  rw [ha, ha, ha]
  exact (mem_cocycles₁_iff b).mp b.2 _ _

theorem class_zero (b : cocycles₁ (inflate E)) (h : N ≤ kernel b)
    (rigid : Subsingleton (H1 E)) : H1π (inflate E) b = 0 := by
  obtain ⟨a, ha⟩ := descend E b h
  obtain ⟨x, hx⟩ := (H1π_eq_zero_iff a).mp (rigid.elim _ 0)
  refine (H1π_eq_zero_iff b).mpr ⟨x, ?_⟩
  funext g
  exact (congrFun hx (g : G ⧸ N)).trans (ha g)

end Descent

/-- After the geometric local condition, vanishing of H¹ on the twist
quotient suffices to kill the original cohomology class. -/
theorem vanishing (S : Set G) (r : G → ℕ) (E : Rep.{u} k (G ⧸ relations S r))
    (rigid : Subsingleton (H1 E)) (b : cocycles₁ (inflate E))
    (boundary : ∀ g ∈ S, ∃ x : E, b g = E.ρ (g : G ⧸ relations S r) x - x) :
    H1π (inflate E) b = 0 := by
  refine class_zero E b (relations_le S r b ?_ boundary) rigid
  intro g hg
  have e : ((g ^ r g : G) : G ⧸ relations S r) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨g, hg, rfl⟩)
  change E.ρ ((g ^ r g : G) : G ⧸ relations S r) = 1
  rw [e, map_one]

end CatLib.Frobenius.TwistQuotient
