/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:45:34 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterWeights

/-! # Folding shifted weights of a simple highest module

The Weyl translate of each shifted weight is either singular or a shifted
alcove label. Only the highest line can contribute at the initial height.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open QuantumGroup QuantumGroup.Lusztig WeightModule
open CategoryTheory Module LieTheory.Affine
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ}
local notation "I" => Fin t.rank
local notation "L" => t.levelForm.lattice

namespace DynkinType
variable (t)

theorem translatedSum_onLattice (w : t.WeylGroup) (x : L) :
    t.translatedSum 0 x =
      sign (t.rootPairing ℝ) w • t.translatedSum 0 (t.onLattice w x) := by
  rw [translatedSum, translatedSum, ← Equiv.sum_comp (Equiv.mulRight w), Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show Equiv.mulRight w v = v*w from rfl, map_mul, mul_comm, Finsupp.smul_single, smul_eq_mul]
  rfl

theorem translatedSum_coordinate_zero (x : L) (i : I) (hi : t.dynkinCoordinates x i = 0) :
    t.translatedSum 0 x = 0 := by
  apply t.translatedSum_wall _ (t.simpleIndex ℝ i)
  apply (mul_eq_zero.mp (show (↑(t.lacing / t.d i) : ℝ) *
      (t.rootPairing ℝ).root' (t.simpleIndex ℝ i) x = 0 from ?_)).resolve_left
    (by exact_mod_cast (t.corootScale_pos i).ne')
  rw [← t.levelForm_simple, t.levelForm.symmetric.eq, ← t.dynkinCoordinates_apply, hi,
    Int.cast_zero]

theorem coordinates_rho : t.dynkinCoordinates t.weylVector = fun _ => 1 :=
  t.dynkinCoordinates.apply_symm_apply _

theorem positive_to_label (z : L)
    (h : ∀ i, 0 < t.dynkinCoordinates z i)
    (hle : t.signedLevel (t.dynkinCoordinates z) ≤
      (k : ℤ) + t.signedLevel (t.dynkinCoordinates t.weylVector)) :
    ∃ b : Weight t k, z = b.shifted := by
  let m := fun i => (t.dynkinCoordinates z i - 1).toNat
  have e : t.dynkinCoordinates z =
      (fun i => (m i : ℤ)) + t.dynkinCoordinates t.weylVector := by
    rw [coordinates_rho]
    ext i
    simp only [m, Pi.add_apply]
    have := h i
    omega
  rw [e, map_add, signedLevel_cast, add_le_add_iff_right] at hle
  refine ⟨⟨m, by exact_mod_cast hle⟩, t.dynkinCoordinates.injective ?_⟩
  rw [e, coordinates_rho]
  ext i
  rw [Weight.coordinates_shifted]
  rfl

end DynkinType

namespace Weight
variable (a : Weight t k) {X : t.WeightModules k} {x : X.obj.V}

theorem top_index [Simple X] (h : GradedHighest a.val X x) :
    ∃! i : X.Index, X.p.degree i = a.degree := by
  obtain ⟨i,hi⟩ : ∃ i, X.p.basis.repr x i ≠ 0 := by
    by_contra! he
    apply h.ne_zero
    apply X.p.basis.repr.injective
    ext i
    rw [he, map_zero, Finsupp.zero_apply]
  have c := X.p.proj_repr a.degree x i
  rw [show X.p.proj a.degree x = x from h.proj] at c
  refine ⟨i, ?_, ?_⟩
  · by_contra he
    rw [ite_eq_right he] at c
    exact hi c
  · intro j hj
    obtain ⟨r,hr⟩ := a.highest_line h (X.p.basis j)
    rw [WeightBasis.proj_basis, ite_eq_left hj] at hr
    have hn : r ≠ 0 := fun he => X.p.basis.ne_zero j (hr.trans (by rw [he, zero_smul]))
    by_contra hji
    have e := congrArg (fun v => X.p.basis.repr v i) hr
    simp only [Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji), map_smul,
      Finsupp.smul_apply, smul_eq_mul] at e
    exact mul_ne_zero hn hi e.symm

private theorem bound_orbit [Simple X] (h : GradedHighest a.val X x)
    (hX : X.HasIntegralWeights) (i : X.Index) (w : t.WeylGroup) :
    let b := t.dynkinCoordinates
      (t.onLattice w (t.dynkinCoordinates.symm (X.p.degree i)))
    t.signedLevel b ≤ t.signedLevel a.degree ∧
    (t.height a.degree ≤ t.height b → a.degree = b) := by
  obtain ⟨e,he⟩ := t.onLattice_word_exists k X hX w
  have hn : e (X.p.basis i) ≠ 0 := (map_ne_zero_iff e e.injective).mpr (X.p.basis.ne_zero i)
  exact ⟨a.level_bound h (he i) hn, a.eq_of_height_ge h (he i) hn⟩

theorem fold_lower [Simple X] (h : GradedHighest a.val X x)
    (hX : X.HasIntegralWeights) (i : X.Index) (hi : X.p.degree i ≠ a.degree) :
    let m := t.dynkinCoordinates.symm (X.p.degree i)
    t.translatedSum 0 (m + t.weylVector) = 0 ∨
      ∃ (b : Weight t k) (c : ℂ), t.height b.degree < t.height a.degree ∧
        t.translatedSum 0 (m + t.weylVector) = c • t.translatedSum 0 b.shifted := by
  intro m
  obtain ⟨w,hd,_,_⟩ := t.dominant_representative (m+t.weylVector)
  let z := t.onLattice w (m+t.weylVector)
  rw [t.translatedSum_onLattice w]
  by_cases hp : ∀ j, 0 < t.dynkinCoordinates z j
  · have e : t.dynkinCoordinates z = t.dynkinCoordinates (t.onLattice w m) +
        t.dynkinCoordinates (t.onLattice w t.weylVector) := by
      rw [← t.coordinates_add]
      exact congrArg _ (Subtype.ext (map_add w.val _ _))
    obtain ⟨hl,hh⟩ := a.bound_orbit h hX i w
    obtain ⟨hl',hh'⟩ := t.rho_bounds w
    have hle : t.signedLevel (t.dynkinCoordinates z) ≤
        (k : ℤ) + t.signedLevel (t.dynkinCoordinates t.weylVector) := by
      rw [e, map_add]
      have ha : t.signedLevel a.degree ≤ k := by
        change t.signedLevel (fun i => (a.val i : ℤ)) ≤ k
        rw [t.signedLevel_cast]
        exact_mod_cast a.property
      exact add_le_add (hl.trans ha) hl'
    obtain ⟨b,hb⟩ := t.positive_to_label z hp hle
    refine Or.inr ⟨b, sign (t.rootPairing ℝ) w, ?_, congrArg (_ • ·) (congrArg _ hb)⟩
    by_contra! hgt
    have e' : b.degree + t.dynkinCoordinates t.weylVector =
        t.dynkinCoordinates (t.onLattice w m) + t.dynkinCoordinates (t.onLattice w t.weylVector) := by
      rw [← e, hb, t.coordinates_rho]
      ext j
      rw [coordinates_shifted]
      rfl
    have he := congrArg t.height e'
    rw [map_add, map_add] at he
    have ht : a.degree = t.dynkinCoordinates (t.onLattice w m) := hh (by
      change t.height a.degree ≤ t.height (t.dynkinCoordinates (t.onLattice w m))
      omega)
    have hw := t.rho_height_eq w (by rw [← ht] at he; omega)
    rw [hw, t.onLattice_one, show m = t.dynkinCoordinates.symm (X.p.degree i) from rfl, Equiv.apply_symm_apply] at ht
    exact hi ht.symm
  · obtain ⟨j,hj⟩ := not_forall.mp hp
    have he := t.translatedSum_coordinate_zero z j (le_antisymm (le_of_not_gt hj) (hd j))
    exact Or.inl ((congrArg (sign (t.rootPairing ℝ) w • ·) he).trans (smul_zero _))

end Weight
end CatLib.WZW
