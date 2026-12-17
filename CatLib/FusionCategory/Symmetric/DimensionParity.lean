/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:48:11 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.PositiveOver
public import CatLib.FusionCategory.Symmetric.ParityGrading
public import CatLib.TensorCategory.Semisimple.GradingCharacter

/-! # Recovering parity from signed integral dimensions

The absolute values of the symmetric dimensions form the Perron
character. Equality in the triangle inequality forces the signs to
multiply on every tensor constituent. The universal grading then
extends these signs to a tensor involution of the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C]

private theorem sign_mul {I : Type*} [Fintype I] (z : I → ℤ) (s : I → ℤˣ)
    (positive : ∀ i, (s i : ℤ) * z i = |z i|) (N : I → ℕ) (i j l : I)
    (mult : z i * z j = ∑ t, (N t : ℤ) * z t)
    (absMult : |z i| * |z j| = ∑ t, (N t : ℤ) * |z t|)
    (hl : 0 < N l) (nz : z l ≠ 0) : s l = s i * s j := by
  let u := s i * s j
  have total : ∑ t, (N t : ℤ) * (|z t| - (u : ℤ) * z t) = 0 := by
    simp_rw [mul_sub, mul_left_comm (N _ : ℤ) (u : ℤ), Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← mult, ← absMult, ← positive, show (u : ℤ) = _ from Units.val_mul _ _]
    ring
  have nn (t) : 0 ≤ (N t : ℤ) * (|z t| - (u : ℤ) * z t) := by
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    rcases Int.units_eq_one_or u with e | e
    · simpa [e] using le_abs_self (z t)
    · simpa [e] using neg_le_abs (z t)
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => nn t)).mp total l (Finset.mem_univ _)
  apply Units.ext
  apply mul_right_cancel₀ nz
  rw [positive]
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (by exact_mod_cast hl.ne'))

omit [CharZero k] in
/-- Extend multiplicative signs by the universal grading, using EGNO 4.14.3. -/
theorem exists_parity_of_signs (s : SimpleClass C → ℤˣ)
    (mul : ∀ (i j l : SimpleClass C), 0 < fusionMultiplicity k i.rep j.rep l.rep →
      s l = s i * s j) :
    ∃ p : Parity C, ∀ i : SimpleClass C, p.app i.rep = ((s i : ℤ) : k) • 𝟙 i.rep := by
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  let σ := Units.map (Int.castRingHom k).toMonoidHom
  let d : SemisimpleGrading k C kˣ :=
    { degree := fun i => σ (s i)
      mul_degree := by
        intro i j l hn
        have h := (composition_coeff_ne_zero_iff k ss i j l).mp hn
        rw [mul i j l (Module.finrank_pos_iff_exists_ne_zero.mpr h), map_mul] }
  let a := TensorIdentityAut.ofCharacter k ss (d.lift _)
  have act (i : SimpleClass C) : a.app i.rep = ((s i : ℤ) : k) • 𝟙 i.rep := by
    dsimp only [a]
    rw [TensorIdentityAut.ofCharacter_app]
    erw [d.lift_degree]
    rfl
  refine ⟨⟨a.app,fun f => a.naturality f,?_,a.app_tensor⟩,act⟩
  intro X
  refine Semisimple.map_ext_simple (𝟭 C) (ss X) ?_
  intro i f
  change f ≫ a.app X ≫ a.app X = f ≫ 𝟙 X
  rw [← Category.assoc, a.naturality, a.naturality, act]
  rcases Int.units_eq_one_or (s i) with e | e <;> simp [e]

variable [SymmetricCategory C]

/-- The positive Koszul modification exists over any algebraically closed
field of characteristic zero. -/
theorem exists_positive_symmetry_over (C : Type*) [Category* C] [FusionCategory k C]
    [SymmetricCategory C] :
    ∃ p : Parity C, letI := p.koszul k; IsPositiveSymmetricOver k C := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let p := (symmetricRibbon C).toBraidingTwist.toPivotal
  choose z hz using fun i : SimpleClass C => symmetricDimension_int k i.rep
  change ∀ i : SimpleClass C, pivotalDimension k p i.rep = (z i : k) at hz
  have fp := fpDim_eq_abs_of_integer_spherical k p z hz (symmetricRibbon C).isSpherical
  have sign (i) : ∃ u : ℤˣ, (u : ℤ) * z i = |z i| := by
    rcases le_total 0 (z i) with h | h
    · exact ⟨1, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp [abs_of_nonpos h]⟩
  choose s hs using sign
  have mul (i j l : SimpleClass C) (h : 0 < fusionMultiplicity k i.rep j.rep l.rep) :
      s l = s i * s j := by
    refine sign_mul z s hs (fun t => fusionMultiplicity k i.rep j.rep t.rep) i j l ?_ ?_ h ?_
    · have eq := (pivotalDimension_tensor k p i.rep j.rep).symm.trans
        (pivotalDimension_sum_simples k p _)
      simp only [hz] at eq
      unfold fusionMultiplicity
      exact_mod_cast eq
    · have eq := (fusionFPDim_tensor k i.rep j.rep).symm.trans (fusionFPDim_sum_simples k _)
      simp only [fp] at eq
      unfold fusionMultiplicity
      exact_mod_cast eq
    · intro e
      have pos := fusionFPDim_rep_pos k l
      rw [fp, e, Int.cast_zero, abs_zero] at pos
      exact lt_irrefl _ pos
  obtain ⟨q, act⟩ := exists_parity_of_signs k s mul
  refine ⟨q, fun i => ⟨(z i).natAbs, (q.dimension_koszul k i.rep).trans ?_⟩⟩
  rw [act, map_smul, smul_eq_mul, ribbonTrace_id_eq_pivotalDimension]
  change _ * pivotalDimension k p i.rep = _
  rw [hz, ← Int.cast_mul, hs, ← Int.natCast_natAbs, Int.cast_natCast]

end CatLib