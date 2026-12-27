/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:14:53 +08:00
-/
module

public import CatLib.Models.SlTwo.ExtensionRigidity
public import CatLib.Models.SlTwo.BosonAlgebra
public import CatLib.FusionCategory.TwoSummandAlgebra.Involution
public import CatLib.FusionCategory.Dimension.Gap

/-! # The A and even D series of SU(2) extensions

The tensor unit and the regular algebra of the highest weight boson
realize the corresponding ranks. The rank and level determine the
algebra up to isomorphism in both series and for E₆.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory FusionCenter Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {k : ℕ}

theorem mult_unit (a : Weight k) : Module.finrank ℂ (line k a ⟶ 𝟙_ (SU2 k)) =
    if a.val ∈ ({0} : Finset ℕ) then 1 else 0 := by
  let := FusionCategory.simpleUnit (C:=SU2 k) ℂ
  rw [finrank_hom_simple_simple ℂ,← SimpleClass.of_eq_iff]
  change (if labels k a = labels k 0 then 1 else 0) = _
  simp only [Equiv.apply_eq_iff_eq, Fin.ext_iff, Fin.val_zero, Finset.mem_singleton]

theorem mult_pair (b : Weight k) (ne : b ≠ 0) (a : Weight k) :
    Module.finrank ℂ (line k a ⟶ (𝟙_ (SU2 k)) ⊞ (labels k b).rep) =
      if a.val ∈ ({0,b.val} : Finset ℕ) then 1 else 0 := by
  rw [TensorCategory.finrank_hom_biprod,mult_unit,
    finrank_hom_simple_simple ℂ,← SimpleClass.of_eq_iff,SimpleClass.of_rep]
  change _ + (if labels k a = labels k b then 1 else 0) = _
  simp only [Equiv.apply_eq_iff_eq, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton]
  have : b.val ≠ 0 := fun e => ne (Fin.ext e)
  split_ifs <;> omega

theorem vacuum_rank (k : ℕ) :
    Nat.card (SimpleClass (RightModules (𝟙_ (SU2 k)))) = k+1 :=
  rank_vacuum _ isSeparable_tensorUnit mult_unit

theorem vacuum_unique_of_iso (A : Mon (SU2 k)) (e : A.X ≅ 𝟙_ (SU2 k)) :
    Nonempty (Mon.trivial (SU2 k) ≅ A) := by
  let := FusionCategory.simpleUnit (C := SU2 k) ℂ
  let : Simple A.X := Simple.of_iso e
  by_contra ne
  have b := two_le_fusionFPDim_of_nontrivial_algebra ℂ A.X (Simple.not_isZero A.X) ne
  rw [fusionFPDim_iso ℂ e,fusionFPDim_unit] at b
  norm_num at b

theorem vacuum_unique (A : Mon (SU2 k)) (h : IsConnectedEtaleAlgebraObject ℂ A.X)
    (rank : Nat.card (SimpleClass (RightModules A.X)) = k+1) :
    Nonempty (Mon.trivial (SU2 k) ≅ A) := by
  have u : IsConnectedEtaleAlgebraObject ℂ (𝟙_ (SU2 k)) :=
    isConnectedEtale_tensorUnit ℂ (TensorCategory.unitEndEquiv (SU2 k) ℂ).bijective
  obtain ⟨e⟩ := iso_of_module_rank h u (rank.trans (vacuum_rank k).symm)
  exact vacuum_unique_of_iso A e

namespace Boson
variable (N : ℕ) (pos : 0 < N)
attribute [local instance] regular
include pos

theorem rank : Nat.card (SimpleClass (RightModules (T N))) = 2*N+2 := by
  rw [rank_fork (by omega) (Nat.even_iff.mpr (by omega)) _ (etale N pos).1.2
    (mult_pair (boson N) (boson_ne_zero pos))]
  omega

theorem unique (A : Mon (SU2 (4*N))) (h : IsConnectedEtaleAlgebraObject ℂ A.X)
    (r : Nat.card (SimpleClass (RightModules A.X)) = 2*N+2) :
    Nonempty (A ≅ Mon.mk (T N)) := by
  obtain ⟨e⟩ := iso_of_module_rank h (etale N pos) (r.trans (rank N pos).symm)
  exact TwoSummandAlgebra.Splitting.nonempty_iso_of_involution ℂ
    (square N).some h (etale N pos) e (Iso.refl _)

end Boson

theorem e6_large : 1 < fusionFPDim ℂ (labels 10 6).rep := by
  rw [(data 10).fpDim 6,qdim_eq_div_sin]
  norm_num
  rw [one_lt_div (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])),
    show Real.pi * 7 / 12 = Real.pi - Real.pi * 5 / 12 by ring,Real.sin_pi_sub]
  apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [Real.pi_pos]

theorem e6_unique_of_separable (A B : Mon (SU2 10))
    (sa : IsSeparableAlgebraObject A.X) (sb : IsSeparableAlgebraObject B.X)
    (a : A.X ≅ (𝟙_ (SU2 10)) ⊞ (labels 10 6).rep) (e : B.X ≅ A.X) :
    Nonempty (A ≅ B) := by
  let := SimpleClass.fintype ℂ (SU2 10)
  apply TwoSummandAlgebra.Splitting.nonempty_iso_of_separable ℂ e6_large _ _
    a (e ≪≫ a) sa sb
  · rw [hom_finrank_symmetric ℂ,
      (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ).symm (Iso.refl _)).finrank_eq]
    exact (label_multiplicity 10 6 6 0).trans (by decide)
  · rw [hom_finrank_symmetric ℂ]
    exact (label_multiplicity 10 6 6 6).trans (by decide)

theorem e6_unique (A B : Mon (SU2 10))
    (ha : IsConnectedEtaleAlgebraObject ℂ A.X) (hb : IsConnectedEtaleAlgebraObject ℂ B.X)
    (ra : Nat.card (SimpleClass (RightModules A.X)) = 6)
    (rb : Nat.card (SimpleClass (RightModules B.X)) = 6) :
    Nonempty (A ≅ B) := by
  obtain ⟨s,sa,ma⟩ := extension_support_rank A.X ha ((standard_positive 10).twist_eq_id ha)
  obtain rfl : s = {0,6} := by rcases sa with h|h|h|h <;> first | omega | exact h.2.1
  obtain ⟨e⟩ := iso_of_module_rank hb ha (rb.trans ra.symm)
  obtain ⟨a⟩ : Nonempty (A.X ≅ (𝟙_ (SU2 10)) ⊞ (labels 10 6).rep) :=
    iso_of_line_multiplicities fun i => (ma i).trans (mult_pair 6 (by decide) i).symm
  exact e6_unique_of_separable A B ha.1.2 hb.1.2 a e

end CatLib.SlTwo.SU2
