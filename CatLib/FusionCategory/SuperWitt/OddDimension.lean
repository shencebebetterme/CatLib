/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:19:40 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.TransparentSimples
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # Odd-dimensional simples outside the symmetric center (EGNO 9.15.5)

In the decomposition of `X ⊗ Xᘁ`, the unit occurs once. The odd line
cannot occur because tensoring by it acts freely on simples. If all the
nontransparent simples had even dimension, the dimensions of the two
sides of this decomposition would have different parity.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperCenter
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C] (s : SuperCenter k C)

/-- The odd line has multiplicity zero in the tensor square of a simple
object with its right dual. -/
theorem oddLine_multiplicity_tensor_dual (X : C) [Simple X] :
    Module.finrank k (s.F.obj (SVec.oddLine k) ⟶ X ⊗ (Xᘁ : C)) = 0 := by
  let L := s.F.obj (SVec.oddLine k)
  obtain ⟨Y, ⟨e⟩, ⟨f⟩⟩ := (SVec.oddLine_invertible k).map s.F
  let : (tensorLeft L).IsEquivalence := (tensorLeftEquivalenceOfInverse e f).isEquivalence_functor
  let : Simple (L ⊗ X) := simple_obj (tensorLeft L) X
  have free := SVec.oddLine_tensor_not_iso k s.F X ((s.transparent L).mp (s.F.obj_mem_essImage _) X)
  rw [← (tensorRightHomLinearEquiv k L X (Xᘁ : C) X).finrank_eq, finrank_hom_simple_simple k]
  exact ite_eq_right free

include s in
/-- An integral slightly degenerate category of dimension greater than two
contains a nontransparent simple of odd Frobenius–Perron dimension. -/
theorem exists_odd_simple_outside_center (integral : IsIntegralFusion (C := C) k)
    (large : 2 < fusionGlobalFPDim (C := C) k) :
    ∃ i : SimpleClass C, ∃ n : ℕ, Odd n ∧ fusionFPDim k i.rep = n ∧ ¬ ∀ Y, Centralizes i.rep Y := by
  classical
  let := SimpleClass.fintype k C
  have natdim (i : SimpleClass C) : ∃ n : ℕ, fusionFPDim k i.rep = n := by
    obtain ⟨z, hz⟩ := integral i.rep
    have pos := fusionFPDim_rep_pos k i
    rw [hz] at pos
    have nonneg : 0 ≤ z := by exact_mod_cast pos.le
    exact ⟨z.toNat, hz.trans (by exact_mod_cast (Int.toNat_of_nonneg nonneg).symm)⟩
  choose d hd using natdim
  obtain ⟨x, hx⟩ := s.exists_nontransparent_simple large
  by_contra miss
  have even (i : SimpleClass C) (outside : ¬ ∀ Y, Centralizes i.rep Y) : Even (d i) := by
    exact (Nat.even_or_odd _).resolve_right fun odd => miss ⟨i, d i, odd, hd i, outside⟩
  let u := fusionUnitClass (C := C) k
  let m (i : SimpleClass C) := Module.finrank k (i.rep ⟶ x.rep ⊗ (x.repᘁ : C))
  have mu : m u = 1 := by
    dsimp only [m, u]
    rw [(Linear.homCongr k (fusionUnitClassRepIso k) (Iso.refl _)).finrank_eq,
      ← (tensorRightHomLinearEquiv k (𝟙_ C) x.rep (x.repᘁ : C) x.rep).finrank_eq,
      (Linear.homCongr k (λ_ x.rep) (Iso.refl _)).finrank_eq, finrank_endomorphism_simple_eq_one k]
  have du : d u = 1 := by
    have eq := hd u
    rw [fusionFPDim_iso k (fusionUnitClassRepIso k), fusionFPDim_unit] at eq
    exact_mod_cast eq.symm
  have even_rest : 2 ∣ ∑ i ∈ Finset.univ.erase u, m i * d i := by
    apply Finset.dvd_sum
    intro i hi
    by_cases h : ∀ Y, Centralizes i.rep Y
    · rcases s.simple_iso_unit_or_odd i.rep h with e | e
      · have same : i = u := by
          rw [← SimpleClass.of_rep i, ← SimpleClass.of_rep u]
          exact SimpleClass.of_eq_iff.mpr ⟨e.some ≪≫ (fusionUnitClassRepIso k).symm⟩
        exact False.elim (Finset.ne_of_mem_erase hi same)
      · have zero : m i = 0 := (Linear.homCongr k e.some (Iso.refl _)).finrank_eq.trans
            (s.oddLine_multiplicity_tensor_dual x.rep)
        simp [zero]
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (even i h)) _
  have square : d x * d x = ∑ i, m i * d i := by
    have h := fusionFPDim_sum_simples k (x.rep ⊗ (x.repᘁ : C))
    rw [fusionFPDim_tensor, fusionFPDim_dual_rep] at h
    simp_rw [hd] at h
    exact_mod_cast h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), mu, du, one_mul] at square
  have even_square : 2 ∣ d x * d x := dvd_mul_of_dvd_left (even_iff_two_dvd.mp (even x hx)) _
  omega

end CatLib.SuperCenter
