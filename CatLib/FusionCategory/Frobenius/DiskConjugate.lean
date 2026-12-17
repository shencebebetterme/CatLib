/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:36:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskReorder

/-! # The conjugacy class of the central four-point group -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid ColoredBraid Sphere
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {K : Type} {n m l j k : ℕ}
    {w : Fin n → I} {u v : Fin m → I}

variable (r : ℕ) (τ : K ≃ I)

local notation "π" => projection r (stabilizer w)

/-- Permutations within individual disks, choices of which equal-colored
markings to use, and the paths to these arrangements all give conjugate maps. -/
theorem slice_conjugate {a a' : Fin m → K} {b b' : Fin l → K}
    {d d' : Fin j → K} {e e' : Fin k → K}
    (ha : content a = content a') (hb : content b = content b')
    (hd : content d = content d') (he : content e = content e')
    (o : Order w (τ ∘ joined a b d e)) (o' : Order w (τ ∘ joined a' b' d' e')) :
    ∃ g : Colored r w, ∀ x, g * slice r τ a b d e o x = slice r τ a' b' d' e' o' x * g := by
  obtain ⟨p,hp,cz,co⟩ := reorder ha hb hd he
  obtain ⟨g,hg⟩ := o.compare o' p (congrArg (τ ∘ ·) hp)
  let c := (MulAut.conj (π g)).toMonoidHom
  have act (x : stabilizer (joined a b d e)) (y : stabilizer (joined a' b' d' e'))
      (h : p * x.val = y.val * p) :
      c (toColored r τ a b d e o x) = toColored r τ a' b' d' e' o' y := by
    have eq := congrArg (π) (hg (relabelBraid τ _ x) (relabelBraid τ _ y) h)
    rw [map_mul,map_mul] at eq
    exact mul_inv_eq_iff_eq_mul.mpr eq
  obtain ⟨z,t⟩ := (endpoints_iff r τ a b d e o _).mp (slice_endpoints r τ a b d e o)
  obtain ⟨z',t'⟩ := (endpoints_iff r τ a' b' d' e' o' _).mp (slice_endpoints r τ a' b' d' e' o')
  have eq : c.comp (slice r τ a b d e o) = slice r τ a' b' d' e' o' := by
    apply Four.hom_ext
    · rw [MonoidHom.comp_apply,z,z']
      exact act _ _ cz.symm.eq
    · rw [MonoidHom.comp_apply,t,t']
      exact act _ _ co.symm.eq
  exact ⟨π g,fun x => mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun eq x)⟩

open groupCohomology Boundary

theorem change_order {G H : Type} [Group G] [Group H] {A : Rep.{0} ℂ G}
    {b : cocycles₁ A} {f f' : H →* G} (hf : TrivialAlong b f)
    (g : G) (hg : ∀ x, g * f x = f' x * g) : TrivialAlong b f' := by
  obtain ⟨y,hy⟩ := hf
  refine ⟨A.ρ g y - b g,fun x => ?_⟩
  have eq := congrArg (fun a => b a) (hg x)
  rw [(mem_cocycles₁_iff b).mp b.2,(mem_cocycles₁_iff b).mp b.2,← hy,map_sub,
    ← Module.End.mul_apply,← map_mul,hg,map_mul,Module.End.mul_apply] at eq
  rw [map_sub,eq_sub_iff_add_eq'.mpr eq.symm]
  abel

end CatLib.Frobenius.Disk
