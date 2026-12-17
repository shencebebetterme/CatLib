/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:48:03 +08:00
-/
module

public import CatLib.LieTheory.RootSystem.Opposition
public import CatLib.Modular.WZW.KacPeterson

/-! # Charge conjugation of integrable weights

Apply the negative of the inverse longest element to the shifted weight.
Freeness of the regular orbits gives involutivity. The sign of the same
element cancels the phase of the squared Kac–Peterson transform.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open LieTheory.Affine AlternatingFourier
open scoped Classical

variable (t : DynkinType) (k : ℕ)

/-- The opposition element of the linear Weyl group. -/
def longest : t.WeylGroup := (opposition (t.rootPairing ℝ) (t.base ℝ)).choose

theorem longest_sign : sign (t.rootPairing ℝ) t.longest = (-1) ^ t.positiveCount :=
  (opposition (t.rootPairing ℝ) (t.base ℝ)).choose_spec.1

/-- Representative of the opposite weight in the alcove. -/
def conjugateWeight (a : Weight t k) : Weight t k :=
  (t.shiftedEquiv k).symm
    ⟨⟨-(t.longest⁻¹).val a.shifted, t.levelForm.lattice.neg_mem
      (t.levelForm.stable t.longest⁻¹ a.shifted)⟩, by
      have h := (opposition (t.rootPairing ℝ) (t.base ℝ)).choose_spec.2 _
        (t.shiftedEquiv k a).property
      rw [map_smul, ← smul_neg] at h
      exact h⟩

theorem conjugateWeight_shifted (a : Weight t k) :
    t.longest.val (t.conjugateWeight k a).shifted = -(a.shifted : Fin t.rank → ℝ) := by
  rw [← t.shiftedEquiv_val]
  unfold conjugateWeight
  rw [Equiv.apply_symm_apply]
  change t.longest.val (-(t.longest.val.symm a.shifted)) = _
  rw [map_neg, LinearEquiv.apply_symm_apply]

/-- Folding a regular orbit into the alcove gives a unique label and a unique Weyl element. -/
theorem orbit_unique (a b : Weight t k) (v w : t.WeylGroup)
    (h : (t.shiftedLevel k : ℝ)⁻¹ • (v.val a.shifted - w.val b.shifted) ∈
      (t.rootPairing ℝ).corootSpan ℤ) : a = b ∧ v = w := by
  let F := t.levelForm
  let := F.quotientAction (t.shiftedLevel k)
  let q : F.lattice → t.LevelGroup k := Submodule.Quotient.mk
  have hi := orbit_injective (t.rootPairing ℝ) (t.base ℝ) F.lattice (t.shiftedLevel k) q
    (F.period (t.base ℝ) _) F.stable (fun _ _ => rfl) (by exact_mod_cast (t.shiftedLevel_pos k).ne')
  have e := hi (a₁ := (t.shiftedEquiv k a, v)) (a₂ := (t.shiftedEquiv k b, w))
    ((F.period (t.base ℝ) _ ⟨_, F.stable v a.shifted⟩ ⟨_, F.stable w b.shifted⟩).mpr h)
  exact ⟨(t.shiftedEquiv k).injective (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

theorem conjugateWeight_involutive : Function.Involutive (t.conjugateWeight k) := by
  intro a
  apply (t.orbit_unique k _ a (t.longest * t.longest) 1 ?_).1
  change _ • (t.longest.val (t.longest.val _) - (a.shifted : Fin t.rank → ℝ)) ∈ _
  rw [conjugateWeight_shifted, map_neg, conjugateWeight_shifted, neg_neg, sub_self, smul_zero]
  exact Submodule.zero_mem _

/-- Charge conjugation in the shifted alcove, `λ + ρ ↦ -w₀⁻¹ (λ + ρ)`. -/
def charge : Equiv.Perm (Weight t k) := (t.conjugateWeight_involutive k).toPerm

@[simp] theorem charge_charge (a : Weight t k) : t.charge k (t.charge k a) = a :=
  t.conjugateWeight_involutive k a

theorem charge_shifted (a : Weight t k) :
    t.longest.val (t.charge k a).shifted = -(a.shifted : Fin t.rank → ℝ) :=
  t.conjugateWeight_shifted k a

/-- The Kac–Peterson transform squares to charge conjugation. -/
theorem normalizedS_square :
    t.normalizedS k ^ 2 = (t.charge k).permMatrix ℂ := by
  let P := t.rootPairing ℝ
  let b := t.base ℝ
  let F := t.levelForm
  let κ := t.shiftedLevel k
  let := F.action
  let := F.quotientAction κ
  let q : F.lattice → t.LevelGroup k := Submodule.Quotient.mk
  let : Fintype (Singular P b F.lattice κ q) := Fintype.ofFinite _
  have nz : (κ : ℝ) ≠ 0 := by exact_mod_cast (t.shiftedLevel_pos k).ne'
  let e := (Equiv.sumCongr (Equiv.prodCongr (t.shiftedEquiv k) (Equiv.refl t.WeylGroup))
      (Equiv.refl _)).trans
    (chart P b F.lattice κ q (F.period b κ) F.stable (fun _ _ => rfl) nz)
  have hs := stabilizer P b F.lattice κ q (F.period b κ) F.stable (fun _ _ => rfl)
    (F.translations κ) (Submodule.Quotient.mk_surjective _) nz
  refine (levelNormalizedMatrix F.form F.symmetric F.lattice κ b.toCoweightBasis F.nondegenerate
    ?_ (fun _ _ => rfl) (fun w x y => F.invariant w x y)
    (sign P) (fun a : Weight t k => q a.shifted) e (fun _ _ => rfl) hs
    (t.charge k) t.longest ?_ t.positiveCount t.longest_sign).1
  · rw [← LevelForm.corootSpan_eq b]
  · intro a
    apply congrArg q
    exact Subtype.ext (t.charge_shifted k a)

end CatLib.WZW.DynkinType
