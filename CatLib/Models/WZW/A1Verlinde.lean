/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:07:03 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeFusion
public import CatLib.Models.SlTwo.Table

/-! # Type A₁ Verlinde coefficients from the minuscule rule

The fundamental weight has orbit `{1, -1}`. The minuscule Pieri formula
therefore gives the path graph action in the character algebra. The unit
and associativity force the remaining products by induction on the first
label, with no input from a categorical realization.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.A1Step
open scoped Classical
set_option backward.isDefEq.respectTransparency false
local notation "A₁" => DynkinType.A 1 le_rfl
variable {k : ℕ}

private def fundamental (hk : 0 < k) : Weight A₁ k :=
  (Weight.equivA1 k).symm ⟨1, Nat.succ_lt_succ hk⟩

private theorem fundamental_minuscule (hk : 0 < k) : (fundamental hk).IsMinuscule := by
  apply ((fundamental hk).minuscule_iff_of_simply_laced rfl).mpr
  change (∑ _ : Fin 1, 1 * (1 : ℕ)) ≤ 1
  simp

private theorem orbit_iff (hk : 0 < k) (z : (A₁).levelForm.lattice) :
    z ∈ Set.range (fundamental hk).translate ↔
      (A₁).dynkinCoordinates z 0 = 1 ∨ (A₁).dynkinCoordinates z 0 = -1 := by
  let a := fundamental hk
  have top : (A₁).dynkinCoordinates a.orbitTop.val 0 = 1 :=
    a.minusculeOrbit_top (fundamental_minuscule hk) 0
  have refl (x : a.Orbit) :
      (A₁).dynkinCoordinates (a.orbitReflect 0 x).val 0 = -(A₁).dynkinCoordinates x.val 0 := by
    rw [a.orbit_coord, DynkinType.cartan_diag]
    omega
  constructor
  · intro hz
    refine a.orbit_induction (p := fun x => (A₁).dynkinCoordinates x.val 0 = 1 ∨
      (A₁).dynkinCoordinates x.val 0 = -1) (Or.inl top) ?_ ⟨z,hz⟩
    intro i x hx
    rw [Subsingleton.elim i 0, refl]
    omega
  · have ex (x : a.Orbit) (e : (A₁).dynkinCoordinates z 0 = (A₁).dynkinCoordinates x.val 0) :
        z ∈ Set.range a.translate := by
      have h : z = x.val := (A₁).dynkinCoordinates.injective (funext fun i => by
        rw [Subsingleton.elim i 0]
        exact e)
      exact h.symm ▸ x.property
    rintro (e | e)
    · exact ex a.orbitTop (e.trans top.symm)
    · exact ex (a.orbitReflect 0 a.orbitTop) (by rw [refl, top, e])

private theorem coordinates_sub (b c : Weight A₁ k) :
    (A₁).dynkinCoordinates (c.shifted - b.shifted) 0 = (c.val 0 : ℤ) - b.val 0 := by
  let z := c.shifted - b.shifted
  have e := congrArg (fun y => (A₁).dynkinCoordinates y 0)
    ((A₁).lattice_add ((A₁).dynkinCoordinates z) ((A₁).dynkinCoordinates b.shifted))
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Pi.add_apply, z,
    sub_add_cancel] at e
  rw [Weight.coordinates_shifted, Weight.coordinates_shifted] at e
  omega

/-- Tensoring with the fundamental character changes the label by one. -/
theorem verlinde_fundamental (hk : 0 < k) (b c : Weight A₁ k) :
    (A₁).verlinde k ((Weight.equivA1 k).symm ⟨1, Nat.succ_lt_succ hk⟩) b c =
      if c.val 0 + 1 = b.val 0 ∨ b.val 0 + 1 = c.val 0 then 1 else 0 := by
  change (A₁).verlinde k (fundamental hk) b c = _
  rw [(fundamental hk).verlinde_minuscule (fundamental_minuscule hk)]
  have e := orbit_iff hk (c.shifted - b.shifted)
  rw [coordinates_sub] at e
  simp only [e]
  split_ifs <;> first | rfl | omega

private def N (k : ℕ) (a b c : Fin (k+1)) :=
  (A₁).verlinde k ((Weight.equivA1 k).symm a) ((Weight.equivA1 k).symm b)
    ((Weight.equivA1 k).symm c)

private theorem N_assoc (a b c d : Fin (k+1)) :
    ∑ j, N k a b j * N k j c d = ∑ j, N k b c j * N k a j d := by
  let e := (Weight.equivA1 k).symm
  let v := (A₁).verlinde k
  exact (Equiv.sum_comp e (fun x => v (e a) (e b) x * v x (e c) (e d))).trans
    (((A₁).verlinde_assoc k (e a) (e b) (e c) (e d)).trans
      (Equiv.sum_comp e (fun x => v (e b) (e c) x * v (e a) x (e d))).symm)

private theorem N_one (hk : 0 < k) (b c : Fin (k+1)) :
    N k ⟨1, Nat.succ_lt_succ hk⟩ b c =
      (SlTwo.fusion k ⟨1, Nat.succ_lt_succ hk⟩ b c : ℂ) := by
  unfold N
  rw [verlinde_fundamental hk, SlTwo.fusion_comm, SlTwo.fusion_one_right hk, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  rfl

private theorem N_eq (a b c : Fin (k+1)) :
    N k a b c = (SlTwo.fusion k a b c : ℂ) := by
  obtain ⟨a,ha⟩ := a
  induction a using Nat.strong_induction_on generalizing c with
  | h n ih =>
    match n with
    | 0 =>
      change (A₁).verlinde k (Weight.vacuum A₁ k) ((Weight.equivA1 k).symm b)
        ((Weight.equivA1 k).symm c) = (SlTwo.fusion k 0 b c : ℂ)
      simp [SlTwo.fusion_zero_left]
    | 1 => exact N_one (by omega) b c
    | n+2 =>
      have hk : 0 < k := by omega
      let x : Fin (k+1) := ⟨1, Nat.succ_lt_succ hk⟩
      let y : Fin (k+1) := ⟨n+1, by omega⟩
      let z : Fin (k+1) := ⟨n+2, ha⟩
      let m (u v w : Fin (k+1)) := (SlTwo.fusion k u v w : ℂ)
      have e : ∑ j, m x y j * m j b c = ∑ j, m y b j * m x j c := by
        unfold m
        exact_mod_cast (SlTwo.table_laws k).assoc x y b c
      have one (u v) : N k x u v = m x u v := N_one hk u v
      have prev (u) : N k y b u = m y b u := ih (n+1) (by omega) u (by omega)
      have diff : ∑ j, m x y j * (N k j b c - m j b c) = 0 := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, sub_eq_zero, e]
        have assoc := N_assoc x y b c
        simp_rw [one, prev] at assoc
        exact assoc
      rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)] at diff
      · have coeff : m x y z = 1 := by
          unfold m x
          rw [SlTwo.fusion_comm, SlTwo.fusion_one_right hk, ite_eq_left (Or.inr rfl),
            Nat.cast_one]
        rw [coeff, one_mul, sub_eq_zero] at diff
        exact diff
      · intro j _ hj
        by_cases h : j.val = n
        · have eq : N k j b c = m j b c := by
            obtain ⟨j,hj'⟩ := j
            dsimp at h
            subst j
            exact ih n (by omega) c hj'
          rw [eq, sub_self, mul_zero]
        · have coeff : m x y j = 0 := by
            unfold m x
            rw [SlTwo.fusion_comm, SlTwo.fusion_one_right hk, ite_eq_right, Nat.cast_zero]
            have hj' : j.val ≠ n + 2 := fun p => hj (Fin.ext p)
            dsimp [y]
            omega
          rw [coeff, zero_mul]

/-- The character algebra has the truncated Clebsch–Gordan coefficients
at every level, including the degenerate one-label level zero. -/
theorem verlinde (k : ℕ) (a b c : Weight A₁ k) :
    (A₁).verlinde k a b c =
      (SlTwo.fusion k (Weight.equivA1 k a) (Weight.equivA1 k b) (Weight.equivA1 k c) : ℂ) := by
  simpa only [N, Equiv.symm_apply_apply] using
    N_eq (Weight.equivA1 k a) (Weight.equivA1 k b) (Weight.equivA1 k c)

end CatLib.WZW.A1Step
