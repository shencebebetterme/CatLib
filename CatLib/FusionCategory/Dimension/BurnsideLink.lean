/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:01:54 +08:00
-/
module

public import CatLib.NumberTheory.IntegralRootAverage
public import CatLib.FusionCategory.Dimension.CoprimeLink
public import CatLib.FusionCategory.ProjectiveCentralizer
public import CatLib.FusionCategory.Sphericalization.PositivePivot
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion
public import CatLib.TensorCategory.Ribbon.Spherical
public import CatLib.FusionCategory.Witt.Positive

/-! # The Burnside alternative for a Hopf link (EGNO 9.15.1)

The S-entry is the dimension-weighted sum of the eigenvalues of double
braiding on the simple summands. Coprimeness makes the normalized entry
integral. An integral average of roots of unity that does not vanish
forces all the eigenvalues in the sum to coincide.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k C : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]

/-- EGNO 9.15.1 over an arbitrary algebraically closed field of
characteristic zero with positive integral ribbon dimensions. -/
theorem projectivelyCentralizes_or_link_eq_zero (r : RibbonStructure C) (d : SimpleClass C → ℕ)
    (pos : ∀ l, 0 < d l) (dim : ∀ l, ribbonTrace k r l.rep (𝟙 _) = d l)
    (i j : SimpleClass C) (cop : (d i).Coprime (d j)) :
    ProjectivelyCentralizes k i.rep j.rep ∨ r.sMatrix k i j = 0 := by
  classical
  by_cases hz : r.sMatrix k i j = 0
  · exact Or.inr hz
  left
  let t := Vafa.twistUnit k r
  let z (l : SimpleClass C) := t l / (t i * t j)
  let n (l : SimpleClass C) := fusionMultiplicity k i.rep j.rep l.rep
  let w (l : SimpleClass C) := n l * d l
  let a := r.sMatrix k i j / ((d i : k) * d j)
  have nz : a ≠ 0 := div_ne_zero hz (mul_ne_zero (Nat.cast_ne_zero.mpr (pos i).ne') (Nat.cast_ne_zero.mpr (pos j).ne'))
  have ints := normalized_link_isIntegral_of_coprime r i j (pos i) (pos j) cop (dim i) (dim j)
  let p := r.toBraidingTwist.toPivotal
  have simpleDim (l) : pivotalDimension k p l.rep = d l :=
    (ribbonTrace_id_eq_pivotalDimension k r l.rep).symm.trans (dim l)
  have size : ∑ l, w l = d i * d j := by
    have eq := (pivotalDimension_sum_simples k p (i.rep ⊗ j.rep)).symm.trans
      (pivotalDimension_tensor k p i.rep j.rep)
    simp_rw [simpleDim] at eq
    exact_mod_cast eq
  have mass : 0 < ∑ l, w l := size ▸ Nat.mul_pos (pos i) (pos j)
  have tors (l) : IsOfFinOrder ((z l : kˣ) : k) := by
    have h : IsOfFinOrder (z l) := by
      rw [show z l = t l * (t i * t j)⁻¹ from div_eq_mul_inv ..]
      exact (Vafa.twistUnit_isOfFinOrder k r l).mul
        ((Vafa.twistUnit_isOfFinOrder k r i).mul (Vafa.twistUnit_isOfFinOrder k r j)).inv
    exact (Units.coeHom k).isOfFinOrder h
  have avg : ∑ l, (w l : k) * (z l : k) = (∑ l, w l : ℕ) * a := by
    have cancel : (d i : k) * d j * a = r.sMatrix k i j := by
      dsimp [a]
      rw [mul_comm _ (r.sMatrix k i j / _),div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr (pos i).ne') (Nat.cast_ne_zero.mpr (pos j).ne'))]
    rw [size,Nat.cast_mul,cancel]
    have bal := sMatrix_balancing_sum_over k r i j
    simp_rw [dim] at bal
    simp only [z,Units.val_div_eq_div_val,Units.val_mul,w]
    change ∑ l, ((n l * d l : ℕ) : k) * (twistScalar k r l / (twistScalar k r i * twistScalar k r j)) = _
    simp only [Nat.cast_mul,mul_div_assoc',← Finset.sum_div]
    have ntwist (l) : twistScalar k r l ≠ 0 := (t l).ne_zero
    rw [div_eq_iff (mul_ne_zero (ntwist i) (ntwist j)),mul_comm (r.sMatrix k i j),bal]
    exact Finset.sum_congr rfl fun _ _ => by dsimp [n]; ring
  apply (projectivelyCentralizes_simple_iff (k := k) _ _).mpr
  refine ⟨Units.mk0 a nz,?_⟩
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := k) _)
  intro l f
  change f ≫ (doubleBraiding i.rep j.rep).hom = f ≫ (a • 𝟙 _)
  by_cases hf : f = 0
  · simp [hf]
  have hn : 0 < n l := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,hf⟩
  have same := eq_of_integral_root_average_over w (fun l => (z l : k)) tors a nz ints mass avg l
    (Nat.mul_pos hn (pos l))
  simpa only [SimpleClass.of_rep,← same,Linear.comp_smul,Category.comp_id] using
    Vafa.doubleBraiding_channel k r f

end CatLib.FusionCenter

namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- For an integral braided fusion category over ℂ, the alternative holds
in the positive ribbon structure without any nondegeneracy assumption.
The two specified natural numbers are the Frobenius–Perron dimensions. -/
theorem integral_coprime_link (integral : IsIntegralFusion (C := C) ℂ) :
    ∃ r : RibbonStructure C, PositiveRibbon r ∧ ∀ (i j : SimpleClass C) (u v : ℕ),
      fusionFPDim ℂ i.rep = u → fusionFPDim ℂ j.rep = v → u.Coprime v →
      ProjectivelyCentralizes ℂ i.rep j.rep ∨ r.sMatrix ℂ i j = 0 := by
  classical
  let := SimpleClass.fintype ℂ C
  obtain ⟨r,pr⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral (integral.isWeaklyIntegral ℂ))
  have dims (l : SimpleClass C) : ∃ n : ℕ, fusionFPDim ℂ l.rep = n := by
    obtain ⟨a,h⟩ := integral l.rep
    have pos : 0 < a := by exact_mod_cast (h ▸ fusionFPDim_rep_pos ℂ l)
    exact ⟨a.toNat,h.trans (by exact_mod_cast (Int.toNat_of_nonneg pos.le).symm)⟩
  choose d hd using dims
  have hpos (l) : 0 < d l := by exact_mod_cast ((hd l) ▸ fusionFPDim_rep_pos ℂ l)
  have hdim (l) : ribbonTrace ℂ r l.rep (𝟙 _) = d l :=
    (pr.dimension l.rep).trans (by exact_mod_cast hd l)
  refine ⟨r,pr,?_⟩
  intro i j u v hi hj cop
  have vi : d i = u := by exact_mod_cast (hd i).symm.trans hi
  have vj : d j = v := by exact_mod_cast (hd j).symm.trans hj
  exact projectivelyCentralizes_or_link_eq_zero r d hpos hdim i j (vi ▸ vj ▸ cop)

end CatLib.FusionCenter
