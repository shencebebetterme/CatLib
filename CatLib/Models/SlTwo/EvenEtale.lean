/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:04:48 +08:00
-/
module

public import CatLib.FusionCategory.EtaleConjugate
public import CatLib.FusionCategory.EtaleTransport
public import CatLib.Models.SlTwo.EvenClassification
public import CatLib.Models.SlTwo.ExtensionClasses

/-! # Connected étale algebras for the odd-level adjoint rule

The ADE list detects complete anisotropy in the standard SU(2) category.
At every odd level this restricts to its even part. Transport along
scalar conjugation and braided equivalence then treats every braided
realization of the even fusion table, without a chosen ribbon structure.
-/

@[expose] public section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace SU2

/-- The nontrivial extension levels are positive multiples of four and
level ten. Level twenty-eight admits two distinct nontrivial extensions. -/
theorem completelyAnisotropic_iff (ℓ : ℕ) :
    IsCompletelyAnisotropic ℂ (SU2 ℓ) ↔ (ℓ = 0 ∨ ¬ 4 ∣ ℓ) ∧ ℓ ≠ 10 := by
  rw [completelyAnisotropic_iff_subsingleton, (extensionClassesEquiv ℓ).subsingleton_congr]
  constructor
  · intro s
    have uniq (r : ℕ) (hr : IsExtensionRank ℓ r) : r = ℓ+1 :=
      congrArg Subtype.val (s.elim ⟨r,hr⟩ ⟨ℓ+1,Or.inl rfl⟩)
    unfold IsExtensionRank at uniq
    have d := uniq (ℓ/2+2)
    have e := uniq 6
    omega
  · intro h
    refine ⟨fun ⟨a,ha⟩ ⟨b,hb⟩ => Subtype.ext ?_⟩
    change a = b
    unfold IsExtensionRank at ha hb
    omega

theorem even_anisotropic_of_odd {ℓ : ℕ} (odd : ℓ % 2 = 1) :
    IsCompletelyAnisotropic ℂ (EvenPart ℓ) :=
  ((completelyAnisotropic_iff ℓ).mpr (by omega)).of_embedding
    (adjoint ℓ).property.ι (adjoint ℓ).property.fullyFaithfulι

theorem evenModel_anisotropic {ℓ : ℕ} (odd : ℓ % 2 = 1) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    IsCompletelyAnisotropic ℂ (evenModel ℓ σ).C :=
  (even_anisotropic_of_odd odd).conjugate σ.toRingEquiv

end SU2

/-- Every odd-level adjoint realization admits only the vacuum algebra,
including composite values of the shifted level. -/
theorem even_anisotropic {ℓ : ℕ} {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)
    (e : Fin (ℓ/2+1) ≃ SimpleClass C) (h : categoryTable ℂ e = evenTable ℓ) :
    IsCompletelyAnisotropic ℂ C := by
  obtain ⟨σ,b⟩ := even_braided_model odd pos e h
  exact (SU2.evenModel_anisotropic odd σ).of_braided_equivalence b

end CatLib.SlTwo
