/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:58:01 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeSpan
public import CatLib.Modular.WZW.ClosedOrbit

/-! # Type-one probes distinguish shifted affine orbits

The unsigned orbit sums on the level torus are Fourier transforms of
the corresponding orbit measures, including stabilizer multiplicities.
Thus probe evaluations detect every distinct shifted affine orbit.
In particular, the first wall can be included in the separation result.
-/

@[expose] public section
noncomputable section
namespace CatLib.AlternatingFourier

/-- The unsigned Fourier orbit sums distinguish all orbits, even non-free ones. -/
theorem orbit_of_kernel_eq {A W : Type*} [AddCommGroup A] [Group W] [Fintype W]
    [Fintype A] [MulAction W A] (B : A →+ AddChar A ℂ)
    (faithful : Function.Injective B) (sym : ∀ x y : A, B x y = B y x)
    {a b : A} (h : ∀ y, kernel B (1 : W →* ℂ) a y = kernel B (1 : W →* ℂ) b y) :
    ∃ w : W, a = w • b := by
  classical
  have e := kernel_pairing B (1 : W →* ℂ) faithful sym a (-a)
  simp_rw [h] at e
  rw [kernel_pairing B _ faithful sym, neg_neg] at e
  by_contra! hn
  have hz : ∀ w : W, w • b ≠ a := fun w => (hn w).symm
  simp only [hz, ite_false, Finset.sum_const_zero, mul_zero, MonoidHom.one_apply,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at e
  have hs : (Finset.univ.filter (fun w : W => w • a = a)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,one_smul _ _⟩⟩
  exact mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero (α := A))
    (by exact_mod_cast (Finset.card_pos.mpr hs).ne') e.symm

end CatLib.AlternatingFourier

namespace CatLib.WZW.DynkinType
open LieTheory.Affine AlternatingFourier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (t : DynkinType) (k : ℕ)

/-- If the characters of all finite type-one modules agree, the two
shifted weights represent the same point modulo the affine Weyl group. -/
theorem affineRelated_of_probe (hk : 1 ≤ k) (a b : Fin t.rank → ℕ)
    (h : ∀ Y : t.TypeOneModules k, t.probeValue k Y a = t.probeValue k Y b) :
    ∃ w, t.affineRelated k w a b := by
  let F := t.levelForm
  let κ := t.shiftedLevel k
  let := F.action
  let := F.quotientAction κ
  let q : F.lattice → t.LevelGroup k := Submodule.Quotient.mk
  let B := levelBicharacter F.form F.symmetric F.lattice κ
  let ε : t.WeylGroup →* ℂ := 1
  have inv := levelBicharacter_invariant F.form F.symmetric F.lattice κ
    (fun (_ : t.WeylGroup) _ => rfl) (fun w x y => F.invariant w x y)
  have sym := levelBicharacter_symmetric F.form F.symmetric F.lattice κ
  have inj : Function.Injective B := by
    refine levelBicharacter_injective _ _ _ _ (t.base ℝ).toCoweightBasis F.nondegenerate ?_
    rw [← LevelForm.corootSpan_eq (t.base ℝ)]
  have eval (d : Fin t.rank → ℕ) (x : F.lattice) :
      kernel B ε (q (t.shiftWeight d)) (q x) =
        ∑ w, t.probePhase k d (t.onLattice w x) := by
    rw [kernel_symmetric B ε inv sym (fun _ => rfl), kernel]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [show ε w = 1 from rfl, one_mul, show B _ _ = _ from sym _ _]
    rfl
  have e (y : t.LevelGroup k) :
      kernel B ε (q (t.shiftWeight a)) y = kernel B ε (q (t.shiftWeight b)) y := by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (eval a x).trans ((t.orbit_sums_of_probe k hk a b h x).trans (eval b x).symm)
  obtain ⟨w,hw⟩ := orbit_of_kernel_eq (W := t.WeylGroup) B inj sym e
  exact ⟨w,(t.affineRelated_iff k w a b).mpr hw⟩

/-- Interior labels and the entire first wall are separated simultaneously. -/
theorem exists_probe_ne (hk : 1 ≤ k) {a b : Weight t (k+1)} (hab : a ≠ b) :
    ∃ Y : t.TypeOneModules k, t.probeValue k Y a.val ≠ t.probeValue k Y b.val := by
  by_contra! h
  obtain ⟨w,hw⟩ := t.affineRelated_of_probe k hk _ _ h
  exact t.closed_orbit_ne k hab w hw

end CatLib.WZW.DynkinType
