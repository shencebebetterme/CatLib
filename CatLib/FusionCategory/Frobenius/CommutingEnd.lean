/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:16:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CommutingSection
public import CatLib.FusionCategory.Frobenius.IntegralCoordinates

/-! # Extending endomorphisms from one simple summand

The maps P ρ(k), where P is a section-equivariant projection onto
the summand and k runs through the kernel, separate the ambient
vectors. On each translate of the summand they are scalar by Schur's
lemma. This characterizes a canonical extension of every endomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.StrandDescent
open Module RankOneUpdate Constituent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {p : G →* H} {s : H →* G}
    {τ : Representation ℂ H W}

structure Summand (ρ : Representation ℂ G V) (s : H →* G) (τ : Representation ℂ H W) where
  i : W →ₗ[ℂ] V
  P : V →ₗ[ℂ] W
  left : ∀ v, P (i v) = v
  inc : ∀ y v, i (τ y v) = ρ (s y) (i v)
  proj : ∀ y v, P (ρ (s y) v) = τ y (P v)

namespace Summand

variable (d : Summand ρ s τ) (c : Commuting ρ p s)
    (irr : ρ.IsIrreducible) (simple : τ.IsIrreducible)

include c in
theorem transport (g k : G) (hk : p k = 1) (v : V) :
    d.P (ρ k (ρ g v)) = τ (p g) (d.P (ρ (k * (g*(s (p g))⁻¹)) v)) := by
  let l := k * (g*(s (p g))⁻¹)
  have hl : p l = 1 := by simp [l,hk,c.retract]
  rw [← d.proj,← End.mul_apply,← End.mul_apply,← (c.commute l hl (p g)).eq,← map_mul,← map_mul]
  rw [show l * s (p g) = k*g by unfold l; group]

include c irr in
theorem separate {v u : V} (h : ∀ k, p k = 1 → d.P (ρ k v) = d.P (ρ k u))
    [Nontrivial W] : v = u := by
  by_contra ne
  have le : Submodule.span ℂ (Set.range fun g => ρ g (v-u)) ≤ LinearMap.ker d.P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    have e := d.transport c g 1 (map_one _) (v-u)
    rw [map_one,End.one_apply,one_mul,map_sub (ρ (g*(s (p g))⁻¹)),map_sub d.P,
      h (g*(s (p g))⁻¹) (by simp [c.retract]),sub_self,map_zero]
      at e
    exact e
  rw [irreducible_orbit_span irr (sub_ne_zero.mpr ne)] at le
  obtain ⟨x,nz⟩ := exists_ne (0 : W)
  exact nz ((d.left x).symm.trans (le (show d.i x ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)))

variable [FiniteDimensional ℂ W]
include c simple in
theorem sandwich (k : G) (hk : p k = 1) : ∃ z : ℂ, ∀ x, d.P (ρ k (d.i x)) = z • x := by
  let A := d.P.comp ((ρ k).comp d.i)
  have eq (y : H) : Commute (τ y) A := by
    apply LinearMap.ext
    intro v
    change τ y (d.P (ρ k (d.i v))) = d.P (ρ k (d.i (τ y v)))
    rw [← d.proj,d.inc,← End.mul_apply,← End.mul_apply,(c.commute k hk y).eq]
  obtain ⟨z,e⟩ := Commuting.schur simple A eq
  exact ⟨z,fun x => LinearMap.congr_fun e x⟩

include c irr simple

private theorem act [Nontrivial W] (X : End ℂ W) (v : V) :
    ∃ u : V, ∀ k, p k = 1 → d.P (ρ k u) = X (d.P (ρ k v)) := by
  obtain ⟨x,nz⟩ := exists_ne (0 : W)
  have nx : d.i x ≠ 0 := by
    intro e
    exact nz ((d.left x).symm.trans ((congrArg d.P e).trans (map_zero _)))
  have hv : v ∈ Submodule.span ℂ (Set.range fun g => ρ g (d.i x)) := by
    rw [irreducible_orbit_span irr nx]; trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨g,rfl⟩ := hv
    obtain ⟨l,hl,e⟩ := c.factor g
    change ∃ u, ∀ k, p k = 1 → d.P (ρ k u) = X (d.P (ρ k (ρ g (d.i x))))
    rw [e,map_mul,End.mul_apply,← d.inc]
    refine ⟨ρ l (d.i (X (τ (p g) x))),fun k hk => ?_⟩
    obtain ⟨z,hz⟩ := d.sandwich c simple (k*l) (by rw [map_mul,hk,hl,one_mul])
    simp only [← End.mul_apply (ρ k) (ρ l),← map_mul,hz,map_smul]
  | zero => exact ⟨0,by simp⟩
  | add v w _ _ a b =>
    obtain ⟨u,e⟩ := a
    obtain ⟨t,f⟩ := b
    exact ⟨u+t,fun k hk => by simp only [map_add,e k hk,f k hk]⟩
  | smul a v _ b =>
    obtain ⟨t,e⟩ := b
    exact ⟨a • t,fun k hk => by simp only [map_smul,e k hk]⟩

theorem extend [Nontrivial W] (X : End ℂ W) :
    ∃ Y : End ℂ V, ∀ k, p k = 1 → ∀ v, d.P (ρ k (Y v)) = X (d.P (ρ k v)) := by
  choose f hf using d.act c irr simple X
  let Y : End ℂ V := {
    toFun := f
    map_add' := fun a b => d.separate c irr (fun k hk => by simp only [hf _ k hk,map_add])
    map_smul' := fun a b => d.separate c irr (fun k hk => by
      simp only [hf _ k hk,map_smul,RingHom.id_apply]) }
  exact ⟨Y,fun k hk v => hf v k hk⟩

end Summand
end CatLib.Frobenius.External.StrandDescent
