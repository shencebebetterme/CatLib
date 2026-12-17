/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:32:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeletionDescent
public import CatLib.FusionCategory.Frobenius.ProfileExchange

/-! # Folding the four-strand action when infinity is inactive -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Forget
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals RankOneUpdate
  Constituent OrderedCover Hexagon FourStrands Profile
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {w : Fin 4 → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

theorem fold_pure (off : Same ρ 4 0) :
    ∃ f : P →* (End ℂ (End ℂ V))ˣ,
      ∀ x : Pure w, adjoint ρ x.val = f (restrictPure w none x) := by
  obtain ⟨f,a,b,z⟩ := pair (edge ρ 0 2) (edge ρ 1 3)
  let r := (projectiveAction ρ).comp (Pure w).subtype
  let u := f.comp (restrictPure w none)
  refine ⟨f,fun x => ?_⟩
  suffices ⊤ ≤ r.eqLocus u from this (Subgroup.mem_top x)
  apply Motion.generated
  intro x y xy
  change edge ρ x y = f (restrictPure w none (Motion.chord w x y))
  have cut : (restrictPure w none (Motion.chord w x y)).val =
      Forget.cut (twist (strand 4) x (y.val-x.val)) none := by
    change Forget.cut (arc w x y).val none = _
    rw [arc_val (by omega) (by omega)]
  generalize restrictPure w none (Motion.chord w x y) = t at cut ⊢
  generalize hx : x.val = i at cut ⊢
  generalize hy : y.val = j at cut ⊢
  by_cases short : j ≤ i+1
  · rw [side ρ (by omega) short (by omega)]
    rw [show j-i = 1 by omega,twist_one,cut_one] at cut
    rw [show t = 1 from Subtype.ext cut,map_one]
  rcases (show (i=0 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=4) ∨ (i=0 ∧ j=3) ∨
      (i=1 ∧ j=4) ∨ (i=0 ∧ j=4) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (a t (cut.trans (cut_A none))).symm
  · exact (b t (cut.trans (cut_B none))).symm
  · rw [off 2 (by decide),Profile.symm ρ 2 0]
    exact (a t (cut.trans (cut_C none))).symm
  · rw [Profile.symm ρ 0 3,← off 3 (by decide),side ρ (by decide) (by decide) (by decide)]
    exact (z t (cut.trans (cut_D none))).symm
  · rw [off 1 (by decide),Profile.symm ρ 1 0,side ρ (by decide) (by decide) (by decide)]
    exact (z t (cut.trans (cut_E none))).symm
  rw [off 0 (by decide),side ρ (by decide) (by decide) (by decide)]
  have eq : t = Three.total id ^ 2 := by
    apply Subtype.ext
    rw [cut,show 4-0 = 4 by decide,full_interval,cut_full]
    rfl
  rw [eq,map_pow,z _ rfl,one_pow]

theorem pure_of_singleton (one : ∃ i, ∀ j, w j = w i → j = i)
    (g : stabilizer w) (h : cut g.val none = 1) : perm w g = 1 := by
  obtain ⟨i,hi⟩ := one
  obtain ⟨t,ht⟩ := endpointPerm_surjective 4 (Equiv.swap 3 i)
  have e : endpointPerm 4 t 3 = i := by rw [ht,Equiv.swap_apply_left]
  have a : endpointPerm 4 (t⁻¹*g.val*t) 3 = 3 := by
    rw [map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,e,
      hi _ (congrFun g.property i),← e]
    exact Equiv.symm_apply_apply _ _
  have p := perm_cut (j := none) (.inl rfl) a
  rw [fold_mul,fold_mul,fold_inv,h,mul_one,inv_mul_cancel,map_one,map_one,
    map_mul,map_mul,map_inv] at p
  exact (MulAut.conj (endpointPerm 4 t)⁻¹).injective (by
    rw [map_one,MulAut.conj_apply,inv_inv]
    exact p.symm)

end CatLib.Frobenius.External.Forget
