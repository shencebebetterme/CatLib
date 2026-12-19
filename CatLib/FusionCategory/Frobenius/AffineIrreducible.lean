/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:32:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NormalRestriction
public import CatLib.FusionCategory.Frobenius.AffineImage

/-! # Affine irreducibility on a normal subgroup

For an irreducible linear action, restriction to a normal subgroup is
semisimple. Among invariant affine subspaces of the restricted action,
a direction of least dimension is unique. It must be invariant under
the whole group, hence zero or the full coefficient space.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.AffineImage
open Boundary groupCohomology TwistQuotient Module Constituent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G : Type} [Group G] {B : Rep.{0} ℂ G} (b : cocycles₁ B)
    (N : Subgroup G) [norm : N.Normal]

abbrev part (B : Rep.{0} ℂ G) (N : Subgroup G) : Representation ℂ N B :=
  B.ρ.comp N.subtype

def Supports (U : Subrepresentation (part B N)) :=
  ∃ x : B, ∀ n : N, transform b n.val x - x ∈ U.toSubmodule

omit norm in
theorem difference (g : G) (x y : B) :
    transform b g x - transform b g y = B.ρ g (x-y) := by
  change B.ρ g x - b g - (B.ρ g y - b g) = _
  rw [sub_sub_sub_cancel_right,map_sub]

variable [FiniteDimensional ℂ B] (irr : B.ρ.IsIrreducible)

omit norm [FiniteDimensional ℂ B] in
theorem inf_supports_ss (ss : (part B N).IsSemisimpleRepresentation) {U W : Subrepresentation (part B N)}
    (h : Supports b N U) (k : Supports b N W) : Supports b N (U ⊓ W) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  obtain ⟨p,i,e⟩ := split ss (U ⊔ W)
  have mem : (p (x-y) : B) ∈ U.toSubmodule ⊔ W.toSubmodule := (p _).property
  obtain ⟨u,hu,w,hw,t⟩ := Submodule.mem_sup.mp mem
  refine ⟨x-u,fun n => ?_⟩
  have d (z a : B) : transform b n.val (z-a) - (z-a) =
      (transform b n.val z - z) - (B.ρ n.val a - a) := by
    have f := difference b n.val z (z-a)
    rw [sub_sub_cancel] at f
    rw [← f]; abel
  rw [d]
  refine ⟨U.toSubmodule.sub_mem (hx n) (U.toSubmodule.sub_mem (U.apply_mem_toSubmodule n hu) hu),?_⟩
  let L := (U ⊔ W).toSubmodule
  let D := B.ρ n.val (x-y) - (x-y)
  have a : D = (transform b n.val x - x) - (transform b n.val y - y) := by
    unfold D
    rw [← difference]; abel
  have hd : D ∈ L := by
    rw [a]
    exact L.sub_mem (Submodule.mem_sup_left (hx n)) (Submodule.mem_sup_right (hy n))
  have z : (p D : B) = D := congrArg Subtype.val (i ⟨D,hd⟩)
  have f : B.ρ n.val (u+w) - (u+w) = D := by
    rw [t,← z]
    unfold D
    rw [map_sub p (B.ρ n.val (x-y)),show B.ρ n.val (x-y) = part B N n (x-y) from rfl,e]
    rfl
  rw [map_add,a] at f
  have g : transform b n.val x - x - (B.ρ n.val u - u) =
      transform b n.val y - y + (B.ρ n.val w - w) := by
    rw [sub_eq_iff_eq_add.mp f.symm]
    abel
  rw [g]
  exact W.toSubmodule.add_mem (hy n) (W.toSubmodule.sub_mem (W.apply_mem_toSubmodule n hw) hw)

include irr in
theorem inf_supports {U W : Subrepresentation (part B N)}
    (h : Supports b N U) (k : Supports b N W) : Supports b N (U ⊓ W) :=
  inf_supports_ss b N (normal_restriction B.ρ N inferInstance) h k

def shifted (g : G) (U : Subrepresentation (part B N)) : Subrepresentation (part B N) where
  toSubmodule := U.toSubmodule.comap (B.ρ g)
  apply_mem_toSubmodule n v hv := by
    have e : B.ρ (g*n.val*g⁻¹) (B.ρ g v) ∈ U.toSubmodule :=
      U.apply_mem_toSubmodule ⟨_,norm.conj_mem _ n.property g⟩ hv
    rw [← End.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,End.mul_apply] at e
    exact e

omit [FiniteDimensional ℂ B] in
theorem shift_supports {U : Subrepresentation (part B N)} (h : Supports b N U) (g : G) :
    Supports b N (shifted N g U) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨(transform b g)⁻¹ x,fun n => ?_⟩
  change B.ρ g (transform b n.val ((transform b g)⁻¹ x) - (transform b g)⁻¹ x) ∈ U.toSubmodule
  rw [← difference,← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,
    ← map_inv,← map_mul,← map_mul,← map_mul,mul_inv_cancel,map_one]
  exact hx ⟨_,norm.conj_mem _ n.property g⟩

/-- For a semisimple restriction, any supporting direction contains a
supporting direction invariant under the entire ambient group. -/
theorem ambient_support (ss : (part B N).IsSemisimpleRepresentation)
    (U : Subrepresentation (part B N)) (h : Supports b N U) :
    ∃ A : Subrepresentation B.ρ, A.toSubmodule ≤ U.toSubmodule ∧
      ∃ v : B, ∀ n : N, transform b n.val v - v ∈ A.toSubmodule := by
  suffices ∀ (k : ℕ) (W : Subrepresentation (part B N)),
      finrank ℂ W.toSubmodule = k → Supports b N W →
      ∃ A : Subrepresentation B.ρ, A.toSubmodule ≤ W.toSubmodule ∧
      ∃ v : B, ∀ n : N, transform b n.val v - v ∈ A.toSubmodule from this _ U rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W dim hw
    by_cases small : ∃ L : Subrepresentation (part B N), L < W ∧ Supports b N L
    · obtain ⟨L,lt,hl⟩ := small
      have rank := Submodule.finrank_lt_finrank_of_lt (show L.toSubmodule < W.toSubmodule from lt)
      obtain ⟨A,le,hA⟩ := ih _ (rank.trans_eq dim) _ rfl hl
      exact ⟨A,le.trans (show L.toSubmodule ≤ W.toSubmodule from lt.le),hA⟩
    have le (L : Subrepresentation (part B N)) (hl : Supports b N L) : W ≤ L := by
      by_contra nle
      have lt : W ⊓ L < W := lt_of_le_of_ne inf_le_left (fun e => nle (inf_eq_left.mp e))
      exact small ⟨_,lt,inf_supports_ss b N ss hw hl⟩
    let A : Subrepresentation B.ρ := {
      toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := fun g _ hv => le _ (shift_supports b N hw g) hv }
    exact ⟨A,le_rfl,hw⟩

include irr in
theorem full_support (bad : ¬ ∃ v : B, N ≤ fixesNegative b v)
    (U : Subrepresentation (part B N)) (h : Supports b N U) : U = ⊤ := by
  obtain ⟨A,le,v,hv⟩ := ambient_support b N (normal_restriction B.ρ N inferInstance) U h
  rcases eq_bot_or_eq_top A with e|e
  · apply (bad ⟨v,?_⟩).elim
    intro g hg
    have c : transform b g v - v ∈ A.toSubmodule := hv ⟨g,hg⟩
    rw [e] at c
    have f : B.ρ g v - b g = v := sub_eq_zero.mp c
    exact sub_eq_iff_eq_add.mpr ((eq_add_of_sub_eq f).trans (add_comm _ _))
  rw [e] at le
  exact top_unique le

include irr in
theorem centralizer_trivial (bad : ¬ ∃ v : B, N ≤ fixesNegative b v)
    (g : G) (v : B) (hv : g ∈ fixesNegative b v)
    (h : ∀ x ∈ N, Commute (send b g) (send b x)) : send b g = 1 := by
  have c (x : N) : Commute (B.ρ g) (B.ρ x.val) := (h _ x.property).map (linear b)
  let L : Subrepresentation (part B N) := {
    toSubmodule := LinearMap.ker (B.ρ g - 1)
    apply_mem_toSubmodule := by
      intro x u hu
      have e : B.ρ g u = u := sub_eq_zero.mp hu
      change B.ρ g (B.ρ x.val u) - B.ρ x.val u = 0
      rw [← End.mul_apply,(c x).eq,End.mul_apply,e,sub_self] }
  have f : transform b g v = v := by
    change B.ρ g v - b g = v
    rw [← show B.ρ g v - v = b g from hv,sub_sub_cancel]
  have t : L = ⊤ := by
    apply full_support b N irr bad
    refine ⟨v,fun x => ?_⟩
    have e : transform b g (transform b x.val v) = transform b x.val (transform b g v) :=
      congrArg (fun k : Equiv.Perm B => k v) ((h _ x.property).map (motion b)).eq
    change B.ρ g (transform b x.val v - v) - (transform b x.val v - v) = 0
    rw [← difference,e,f,sub_self]
  have a (u : B) : B.ρ g u = u :=
    sub_eq_zero.mp (show u ∈ L.toSubmodule by rw [t]; trivial)
  have z : b g = 0 := by rw [← show B.ρ g v - v = b g from hv,a,sub_self]
  apply Subtype.ext
  apply Prod.ext
  · exact Units.ext (LinearMap.ext a)
  apply Equiv.ext
  intro u
  change B.ρ g u - b g = u
  rw [a,z,sub_zero]

end CatLib.Frobenius.External.AffineImage
