/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:46:22 +08:00
-/
module

public import CatLib.GroupTheory.ChiefSectionTwo
public import CatLib.RepresentationTheory.Projective.OrthogonalDescent

/-! # Minimal failures can only have moved central sections of exponent two

The scalar and orthogonal descents are applied to the same minimality
condition. This excludes three cases independently of simple group
classification.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

namespace CoprimeWeight
variable {K P : Subgroup E} {p : ℕ} [Finite E] [IsAlgClosed k]
    (d : CoprimeWeight G A K P χ p)
    (fail : ¬ NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ)
    (min : SmallerSections k A K p)

include d fail min

/-- Every central chief section is fully ramified, moved by P/A
and elementary abelian of exponent two. -/
theorem minimal_chief (ab : A < B) (bk : B ≤ K) (nb : G ≤ normalizer (B : Set E))
    (central : ⁅K,B⁆ ≤ A)
    (minimal : ∀ C : Subgroup E, G ≤ normalizer (C : Set E) → A < C → C ≤ B → B ≤ C) :
    NoRegularCosets B A χ ∧ B ⊓ (G ⊓ normalizer (P : Set E)) = A ∧
      ∀ b ∈ B, b ^ 2 ∈ A := by
  have comm := (commutator_mono_left bk).trans central
  have full := d.weight.pairing_dichotomy ab.le (bk.trans d.kg) nb comm minimal
  have f : NoRegularCosets B A χ := full.resolve_left (by
    intro sym
    obtain ⟨J, φ, small, smaller, bad⟩ := d.scalar_descent ab bk nb central minimal sym fail
    exact bad (min _ _ _ _ _ ab.le inf_le_left small smaller))
  have no : ¬ (B ≤ G ⊓ normalizer (P : Set E) ∨
      B ⊓ (G ⊓ normalizer (P : Set E)) = A ∧ ¬ 2 ∣ A.relIndex B) := by
    intro branch
    obtain ⟨D, C, ck, e, lt, bad⟩ := d.orthogonal_descent ab bk nb central f branch fail
    exact bad (min _ _ _ _ _ le_rfl ck e lt)
  rcases coprime_section_dichotomy ab.le bk d.kg d.ap d.pg d.weight.normal nb d.normal
      d.product d.inter central minimal with fixed | ⟨_, moved⟩
  · exact (no (.inl (le_inf (bk.trans d.kg)
      (le_normalizer_iff_commutator_le_left.mpr (fixed.trans d.ap))))).elim
  have even : 2 ∣ A.relIndex B := by
    by_contra odd
    exact no (.inr ⟨moved, odd⟩)
  exact ⟨f, moved, chief_section_exponent_two ab.le (bk.trans d.kg)
    d.weight.normal nb comm minimal even⟩

end CoprimeWeight
end CatLib.ProjectiveRep
