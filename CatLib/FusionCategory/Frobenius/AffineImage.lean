/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:23:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TripleBoundary
public import CatLib.RepresentationTheory.Chevalley

/-! # The affine image of a nontrivial cocycle on a simple module

Keep track of the linear action and the affine action together.
A primitive is a fixed point. A central element either gives a
unique fixed point or translates by an invariant vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.AffineImage
open Boundary groupCohomology TwistQuotient Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {G H : Type} [Group G] [Group H] {B : Rep.{0} ℂ G} (b : cocycles₁ B)

def affine (g : G) : Equiv.Perm B where
  toFun v := B.ρ g v - b g
  invFun v := B.ρ g⁻¹ (v + b g)
  left_inv v := by dsimp only; rw [sub_add_cancel,Representation.inv_self_apply]
  right_inv v := by dsimp only; rw [Representation.self_inv_apply,add_sub_cancel_right]

def transform : G →* Equiv.Perm B where
  toFun := affine b
  map_one' := Equiv.ext fun v => by
    change B.ρ 1 v - b 1 = v
    rw [map_one,End.one_apply,cocycles₁_map_one,sub_zero]
  map_mul' g h := Equiv.ext fun v => by
    change B.ρ (g*h) v - b (g*h) = B.ρ g (B.ρ h v - b h) - b g
    rw [map_mul,End.mul_apply,(mem_cocycles₁_iff b).mp b.2,map_sub]; abel

def both := B.ρ.toHomUnits.prod (transform b)
abbrev Image := (both b).range
abbrev send : G →* Image b := (both b).rangeRestrict

def linear : Representation ℂ (Image b) B :=
  (Units.coeHom _).comp ((MonoidHom.fst _ _).comp (Image b).subtype)

def motion : Image b →* Equiv.Perm B := (MonoidHom.snd _ _).comp (Image b).subtype

theorem onto : Function.Surjective (send b) := (both b).rangeRestrict_surjective

theorem send_apply (g : G) (v : B) : motion b (send b g) v = B.ρ g v - b g := rfl

theorem central (irr : B.ρ.IsIrreducible) [FiniteDimensional ℂ B]
    (nontriv : ¬ ∀ g v, B.ρ g v = v) (bad : H1π B b ≠ 0)
    (z : Image b) (hz : ∀ g, Commute g z) : z = 1 := by
  obtain ⟨x,rfl⟩ := onto b z
  have c (g : G) : Commute (B.ρ g) (B.ρ x) := (hz (send b g)).map (linear b)
  have a (g : G) (v : B) : B.ρ g (B.ρ x v - b x) - b g =
      B.ρ x (B.ρ g v - b g) - b x :=
    congrArg (fun f : Equiv.Perm B => f v) ((hz (send b g)).map (motion b)).eq
  let L : Subrepresentation B.ρ := {
    toSubmodule := LinearMap.ker (B.ρ x - 1)
    apply_mem_toSubmodule := by
      intro g v hv
      have e : B.ρ x v = v := sub_eq_zero.mp hv
      change B.ρ x (B.ρ g v) - B.ρ g v = 0
      rw [← End.mul_apply,← (c g).eq,End.mul_apply,e,sub_self] }
  rcases eq_bot_or_eq_top L with t|t
  · exfalso
    have inj : Function.Injective (B.ρ x - 1 : End ℂ B) := by
      apply LinearMap.ker_eq_bot.mp
      exact congrArg Subrepresentation.toSubmodule t
    obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective.mp inj) (b x)
    have fix : B.ρ x v - b x = v := by
      change B.ρ x v - v = b x at hv
      rw [← hv,sub_sub_cancel]
    apply bad
    apply (H1π_eq_zero_iff b).mpr
    refine ⟨v,funext fun g => ?_⟩
    have e := a g v
    rw [fix] at e
    have swap {u t w : B} (k : u - t = w) : u - w = t := by rw [← k,sub_sub_cancel]
    have he : B.ρ g v - b g = v := by
      apply inj
      rw [hv]
      change B.ρ x (B.ρ g v - b g) - (B.ρ g v - b g) = b x
      exact swap e.symm
    exact swap he
  have trivialX (v : B) : B.ρ x v = v :=
    sub_eq_zero.mp (show v ∈ L.toSubmodule by rw [t]; trivial)
  let I : Subrepresentation B.ρ := {
    toSubmodule := B.ρ.invariants
    apply_mem_toSubmodule := by
      intro g v hv
      rw [hv g]; exact hv }
  have h : b x ∈ I.toSubmodule := by
    intro g
    have e := a g 0
    rw [trivialX,trivialX,map_zero,zero_sub,map_neg,zero_sub] at e
    apply neg_injective
    exact sub_left_inj.mp (by rw [e]; abel : -(B.ρ g (b x)) - b g = -(b x) - b g)
  have van : b x = 0 := by
    rcases eq_bot_or_eq_top I with u|u
    · rw [u] at h; exact h
    exact (nontriv fun g v => (show v ∈ I.toSubmodule by rw [u]; trivial) g).elim
  apply Subtype.ext
  apply Prod.ext
  · exact Units.ext (LinearMap.ext trivialX)
  · apply Equiv.ext
    intro v
    change B.ρ x v - b x = v
    rw [trivialX,van,sub_zero]

theorem affine_formula (x : Image b) (v : B) :
    motion b x v = linear b x v + motion b x 0 := by
  obtain ⟨g,rfl⟩ := onto b x
  rw [send_apply,send_apply,map_zero,zero_sub,sub_eq_add_neg]
  rfl

/-- Pull back to a group with joint restriction and the same affine image. -/
theorem detect [FiniteDimensional ℂ B] (irr : B.ρ.IsIrreducible)
    {J : Type} {K : J → Type} [∀ j, Group (K j)] {d : ∀ j, K j →* H}
    (joint : JointRestriction d) (q : H →* Image b) (surj : Function.Surjective q)
    (loc : ∀ j, ∃ v : B, ∀ t, motion b (q (d j t)) v = v) : H1π B b = 0 := by
  let C := Rep.of ((linear b).comp q)
  have same : Set.range B.ρ = Set.range C.ρ := by
    ext T
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨u,hu⟩ := surj (send b g)
      exact ⟨u,congrArg (linear b) hu⟩
    rintro ⟨u,rfl⟩
    obtain ⟨g,hg⟩ := onto b (q u)
    exact ⟨g,congrArg (linear b) hg⟩
  have ss : C.ρ.IsSemisimpleRepresentation := by
    apply (RepresentationTheory.semisimple_iff_of_span_eq B.ρ C.ρ (by rw [same])).mp
    constructor
    intro L
    rcases eq_bot_or_eq_top L with e|e
    · exact ⟨⊤,by rw [e]; exact isCompl_bot_top⟩
    exact ⟨⊥,by rw [e]; exact isCompl_top_bot⟩
  let f := (motion b).comp q
  have act (g : H) (v : B) : f g v = C.ρ g v + f g 0 := affine_formula b (q g) v
  let c : cocycles₁ C := ⟨fun g => -f g 0,(mem_cocycles₁_iff _).mpr fun g h => by
    change -f (g*h) 0 = C.ρ g (-f h 0) + -f g 0
    rw [map_mul,Equiv.Perm.mul_apply,act,map_neg,neg_add]⟩
  have zero : H1π C c = 0 := by
    apply joint C ss c
    intro j
    obtain ⟨v,hv⟩ := loc j
    apply (trivialAlong_iff _ _).mp
    refine ⟨v,fun t => ?_⟩
    have e : f (d j t) v = v := hv t
    rw [act] at e
    change C.ρ (d j t) v - v = -f (d j t) 0
    exact (show ∀ x y z : B, x + y = z → x - z = -y from
      fun _ _ _ h => by rw [← h]; abel) _ _ _ e
  obtain ⟨v,hv⟩ := (H1π_eq_zero_iff c).mp zero
  apply (H1π_eq_zero_iff b).mpr
  refine ⟨v,funext fun g => ?_⟩
  obtain ⟨u,hu⟩ := surj (send b g)
  have e : linear b (q u) v - v = -motion b (q u) 0 := congrFun hv u
  rw [hu,send_apply,map_zero,zero_sub,neg_neg] at e
  exact e

end CatLib.Frobenius.External.AffineImage
