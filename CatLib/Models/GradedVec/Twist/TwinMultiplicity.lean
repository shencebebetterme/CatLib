/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:13:51 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinCharacterLeft
public import CatLib.CategoryTheory.Semisimple.Multiplicity

/-! # Anyon decomposition of twisted equivariant subgroup algebras

*Twin Algebras: Condensable Algebras beyond Anyons*, arXiv:2605.31602v2,
Proposition II.7, equations (II.13)–(II.18).

Dependency graph: the Reynolds projection computes the central Hom dimension.
The projective character of each simple and the fixed-coset character of
the transferred algebra compute the two inputs. Semisimplicity turns the
resulting multiplicities into an isomorphism with a biproduct in the center.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter TwistedGradedVec
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center FiniteAbelianCategory.finite_simples

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

namespace TwistedDouble

/-- The biproduct `⨁ z, S_z^{⊕ m(z)}` in the center, indexed via
`z = ([a],[π]) ↔ [S_z]`. -/
abbrev labelSum (m : SimpleLabel ω → ℕ) : Center (TwistedGradedVec ω h) :=
  SimpleClass.biproduct (fun s => m ((centerClassification h n).symm s))

/-- Every central object `Y` decomposes into the simples `S_z` with multiplicities
`dim Hom(S_z,Y)`, since over ℂ the simple endomorphism rings have dimension one. -/
def labelDecomposition (Y : Center (TwistedGradedVec ω h)) :
    Y ≅ labelSum h n (fun z => Module.finrank ℂ ((centerClassification h n z).rep ⟶ Y)) := by
  refine (IsMultifusionCategory.semisimple (k := ℂ) Y).isoSimpleBiproduct ℂ _ ?_
  intro s
  rw [finrank_endomorphism_simple_eq_one ℂ s.rep, mul_one]
  exact congrArg (fun t : SimpleClass (Center (TwistedGradedVec ω h)) =>
    Module.finrank ℂ (t.rep ⟶ Y)) ((centerClassification h n).apply_symm_apply s).symm

/-- Multiplicity of a simple `S_z` in an arbitrary `Y ∈ Z(Vec_G^ω)`, expressed
using the character induced from the projective centralizer representation. -/
theorem labelMultiplicity (u : IsUnitaryAssociator ω) (Y : Center (TwistedGradedVec ω h))
    (z : SimpleLabel ω) :
    (Module.finrank ℂ ((centerClassification h n z).rep ⟶ Y) : ℂ) =
      (∑ a, ∑ b, star (labelCharacter z a b) * fluxCharacter Y a b) / Fintype.card G := by
  rw [hom_finrank_eq_hermitian_sum _ _ n u]
  simp_rw [fluxCharacter_label h n]

include h n in
/-- The projective characters attached to distinct simple labels are orthogonal,
and each has norm one for the normalized commuting-pair sum. -/
theorem labelCharacter_orthogonality (u : IsUnitaryAssociator ω) (z w : SimpleLabel ω) :
    (∑ a, ∑ b, star (labelCharacter z a b) * labelCharacter w a b) / Fintype.card G =
      if z = w then (1 : ℂ) else 0 := by
  have e := labelMultiplicity h n u (centerClassification h n w).rep z
  simp_rw [fluxCharacter_label h n] at e
  rw [← e, finrank_hom_simple_simple ℂ, ← SimpleClass.of_eq_iff, SimpleClass.of_rep,
    SimpleClass.of_rep, (centerClassification h n).injective.eq_iff]
  simp

end TwistedDouble

namespace TwistedEtaleDatum
open TwistedDouble
variable (P : TwistedEtaleDatum ω)

/-- Proposition II.7, equation (II.14), for any representatives `s : G/H → G`.
The factors are the conjugate simple character and the coset sum of (II.18).
The fixed-coset condition is `y⁻¹by ∈ H`, equivalently `byH = yH`. -/
theorem simpleMultiplicityWith (u : IsUnitaryAssociator ω)
    (s : G ⧸ P.H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q) (z : SimpleLabel ω) :
    (Module.finrank ℂ ((centerClassification h n z).rep ⟶ (P.algebra h n).X) : ℂ) =
      (∑ a, ∑ b, star (labelCharacter z a b) * P.sectionCharacterWith s a b) /
        Fintype.card G := by
  rw [labelMultiplicity h n u]
  simp_rw [P.fluxCharacter_algebra_with h n s hs]

/-- The multiplicity of the actual central simple `S_z` in `A(H,F,γ,ε)` is
`|G|⁻¹ ∑_{a,b} conj(χ_z(a,b)) χ_A(a,b)`, with both characters explicit.
In CatLib both use right transports, inverse to the paper's left action. -/
theorem simpleMultiplicity (u : IsUnitaryAssociator ω) (z : SimpleLabel ω) :
    (Module.finrank ℂ ((centerClassification h n z).rep ⟶ (P.algebra h n).X) : ℂ) =
      (∑ a, ∑ b, star (labelCharacter z a b) * P.sectionCharacter a b) /
        Fintype.card G :=
  P.simpleMultiplicityWith h n u _ (fun q => QuotientGroup.out_eq' q) z

/-- Equation (II.14) in the paper's left-action convention. Inverse transport
on the simple gives `Tr ρ_a(b)`, and the fixed-coset sum has coefficient
`θ_d(t,y⁻¹) ε_t(d) / θ_d(y⁻¹,b)` for `d = y⁻¹ay` and `t = y⁻¹by`. -/
theorem simpleMultiplicityLeft (u : IsUnitaryAssociator ω)
    (s : G ⧸ P.H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q) (z : SimpleLabel ω) :
    (Module.finrank ℂ ((centerClassification h n z).rep ⟶ (P.algebra h n).X) : ℂ) =
      (∑ a, ∑ b, star (inverseFluxCharacter (centerClassification h n z).rep a b) *
        P.leftSectionCharacterWith s a b) / Fintype.card G := by
  rw [hom_finrank_eq_character_sum _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  simp_rw [P.inverseFluxCharacter_algebra_with h n s hs, inverseFluxCharacter_eq_star _ n u,
    star_star]

/-- Proposition II.7, equations (II.13) and (II.14). The algebra's underlying
central object is isomorphic to `⨁ z, S_z^{⊕ m(z)}`, with `m(z)` given by
the projective character and fixed-coset sum. -/
theorem anyonDecomposition (u : IsUnitaryAssociator ω) :
    ∃ m : SimpleLabel ω → ℕ, Nonempty ((P.algebra h n).X ≅ labelSum h n m) ∧
      ∀ z, (m z : ℂ) = (∑ a, ∑ b, star (labelCharacter z a b) * P.sectionCharacter a b) /
        Fintype.card G :=
  ⟨_, ⟨labelDecomposition h n (P.algebra h n).X⟩, P.simpleMultiplicity h n u⟩

end TwistedEtaleDatum
end CatLib
