/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:51:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CuspRotations

/-! # Frobenius lifts with a prescribed value on a Kummer parameter -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


variable {q : ℕ} {α : RingAut N}

structure AtCusp (U : ValuationSubring N) (q : ℕ) (α : RingAut N) : Prop where
  stable : ∀ a, α a ∈ U ↔ a ∈ U
  power : ∀ a ∈ U, U.valuation (α a - a ^ q) < 1

theorem preserves_small (h : ∀ a, α a ∈ U ↔ a ∈ U) (v : N) :
    U.valuation (α v) < 1 ↔ U.valuation v < 1 := by
  have e : U.comap α.toRingHom = U := SetLike.ext h
  exact (small_preimage (W := U) α.toRingHom v).symm.trans (by rw [e])

theorem Coord.special [IsAlgClosed k] [Algebra.IsAlgebraic (Base k x) N]
    (c : Coord x t) (a : constants k U) (sm : U.valuation t < 1)
    (h : ∀ v, α v ∈ U ↔ v ∈ U)
    (sc : ∀ d, α (algebraMap k N d) = algebraMap k N (d^q)) : AtCusp U q α := by
  have : Algebra.IsAlgebraic (Base k t) N := by rw [Base,← c.field]; infer_instance
  refine ⟨h,fun v m => ?_⟩
  obtain ⟨d,e⟩ := cusp_residue a sm (residue U ⟨v,m⟩)
  let w : U := ⟨_,a d⟩
  have u : residue U w = residue U ⟨v,m⟩ := e
  have eq : residue U (w ^ q) = residue U ((⟨v,m⟩ : U) ^ q) := by rw [map_pow,map_pow,u]
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,U.valuation_lt_one_iff] at u eq
  have l := (preserves_small h _).mpr u
  change U.valuation (α (algebraMap k N d - v)) < 1 at l
  rw [map_sub,sc,map_pow,U.valuation.map_sub_swap] at l
  change U.valuation ((algebraMap k N d)^q - v^q) < 1 at eq
  have r := (U.valuation.map_add _ _).trans_lt (max_lt l eq)
  rwa [sub_add_sub_cancel] at r

theorem prescribed_power [IsAlgClosed N] [IsAlgClosed k] [Infinite k]
    [Algebra.IsAlgebraic (Base k x) N]
    (tr : Transcendental k x) (c : Coord x t) (h : constants k W) (sm : W.valuation t < 1)
    (root : y ^ m = t) (other : u ^ m = t) (σ : RingAut k) (eq : ∀ d, σ d = d^q) :
    ∃ g : RingAut N, (∀ d, g (algebraMap k N d) = algebraMap k N (d^q)) ∧
      g x = x ∧ g y = u ∧ AtCusp W q g := by
  obtain ⟨g,s,v,j,l⟩ := rotate tr c h sm root other σ
  have f (d) := (s d).trans (congrArg (algebraMap k N) (eq d))
  exact ⟨g,f,v,j,c.special h sm l f⟩

theorem prescribed_inertia [IsAlgClosed N] [IsAlgClosed k] [Infinite k]
    [Algebra.IsAlgebraic (Base k x) N]
    (tr : Transcendental k x) (c : Coord x t) (h : constants k W) (sm : W.valuation t < 1)
    (root : y ^ m = t) (other : u ^ m = t) :
    ∃ g ∈ Axis.stabilizing (Base k x) W, g y = u := by
  obtain ⟨g,s,v,j,l⟩ := prescribed_power (q := 1) tr c h sm root other 1 (fun d => (pow_one d).symm)
  have f (d) : g (algebraMap k N d) = algebraMap k N d := by rw [s,pow_one]
  let b : Γ k x := AlgEquiv.ofRingEquiv (f := g)
    (fun a => fixed_vars f (z := pt x) (fun _ => v) a.2)
  exact ⟨b,⟨l.stable,fun v a => by simpa only [pow_one] using! l.power v a⟩,j⟩

theorem change_place {d : RingAut N} (h : ∀ a, d a ∈ W ↔ a ∈ U) (e : AtCusp U q α) :
    AtCusp W q (d * α * d⁻¹) := by
  have c : W.comap d.toRingHom = U := SetLike.ext h
  constructor
  · intro a
    change d (α (d.symm a)) ∈ W ↔ a ∈ W
    rw [h,e.stable,← h,d.apply_symm_apply]
  intro a m
  have b : d.symm a ∈ U := (h _).mp (by rwa [d.apply_symm_apply])
  have v := (small_preimage (W := W) d.toRingHom (α (d.symm a) - d.symm a ^ q)).mp
    (by rw [c]; exact e.power _ b)
  rw [map_sub,map_pow,show d.toRingHom (d.symm a) = a from d.apply_symm_apply a] at v
  exact v

theorem conjugate_inertia {g : Γ k x} (d : Γ k x) (h : ∀ a, d a ∈ W ↔ a ∈ U)
    (e : g ∈ Axis.stabilizing (Base k x) U) :
    d*g*d⁻¹ ∈ Axis.stabilizing (Base k x) W := by
  have v : AtCusp U 1 g.toRingEquiv :=
    ⟨e.1,fun a m => by rw [pow_one]; exact e.2 _ m⟩
  have r := change_place (d := d.toRingEquiv) h v
  exact ⟨r.stable,fun a m => by simpa only [pow_one] using! r.power _ m⟩

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
