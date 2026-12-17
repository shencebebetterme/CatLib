/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:47:58 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.TwoPrimeSimples
public import CatLib.FusionCategory.Dimension.Lagrange
public import CatLib.FusionCategory.Symmetric.Deligne
public import CatLib.Models.FiniteGroupRepresentations.LinearCharacter

/-! # The finite-group reduction in EGNO 9.15.7

A nontrivial symmetric fusion subcategory is tensor equivalent to Rep(G).
The possibly modified braiding on Rep(G) does not change its tensor unit,
its character lines, or its Frobenius–Perron dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical CatLib.FiniteGroupRepresentations
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A nontrivial character line in a super-Tannakian subcategory pulls back
to a nonunit invertible in the ambient category. The order of the group
divides the integral global dimension by categorical Lagrange. -/
theorem exists_invertible_of_symmetric_character {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (S : ClosedSimpleClasses ℂ C) (nontrivial : ClosedSimpleClasses.trivial ℂ < S)
    (sym : S ≤ S.centralizer) {N : ℕ} (total : fusionGlobalFPDim (C := C) ℂ = N)
    (line : ∀ (G : Type) [Group G] [Finite G] [Nontrivial G], Nat.card G ∣ N →
      ∃ X : FDRep ℂ G, Simple X ∧ fusionFPDim ℂ X = 1 ∧ ¬ Nonempty (X ≅ 𝟙_ _)) :
    ∃ i : SimpleClass C, i ≠ fusionUnitClass ℂ ∧ IsTensorInvertible i.rep := by
  let := SimpleClass.fintype ℂ C
  let := S.fusionCategory
  let : SymmetricCategory S.Category := by
    refine { symmetry := ?_ }
    intro X Y
    apply ObjectProperty.hom_ext
    have hx := (ClosedSimpleClasses.property_le_iff _ _).mpr sym X.obj X.property
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property] at hx
    exact hx Y.obj Y.property
  let := SymmetricFusionCategory.ofExisting ℂ S.Category
  obtain ⟨G, _, fin, u, central, square, ⟨E⟩⟩ := exists_super_rep_equivalence S.Category
  let : Finite G := fin
  let : BraidedCategory (FDRep ℂ G) := (Tannaka.representationSymmetry ℂ u central square).toBraidedCategory
  have order : S.fpDim = Nat.card G :=
    (fusionGlobalFPDim_equivalence ℂ E.equiv).trans (FiniteGroupRepresentations.globalFPDim ℂ G)
  have large := ClosedSimpleClasses.strictMono_fpDim nontrivial
  rw [ClosedSimpleClasses.fpDim_trivial, order] at large
  have pos : 1 < Nat.card G := by exact_mod_cast large
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp pos
  have dvd := dvd_of_integral_natCast_div (K := ℝ) (Nat.zero_lt_of_lt pos).ne' (by
    simpa only [ClosedSimpleClasses.fpIndex, total, order] using S.fpIndex_isIntegral)
  obtain ⟨X, simple, dim, nu⟩ := line G dvd
  let F := E.symm.equiv.functor ⋙ S.property.ι
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  let := FusionImage.simple ℂ F ff X
  let i := SimpleClass.of (F.obj X)
  let e := SimpleClass.repOfIso (F.obj X)
  refine ⟨i, ?_, tensorInvertible_of_fusionFPDim_sq ℂ i ?_⟩
  · intro hi
    apply nu
    let eq := e.symm ≪≫ eqToIso (congrArg SimpleClass.rep hi) ≪≫ fusionUnitClassRepIso ℂ ≪≫ Functor.Monoidal.εIso F
    exact ⟨ff.preimageIso eq⟩
  · rw [fusionFPDim_iso ℂ e, fusionFPDim_map ℂ F (fun A B => (Functor.Monoidal.μIso F A B).symm)
      (Functor.Monoidal.εIso F).symm, dim, one_pow]

/-- Reduction of EGNO 9.15.7 to solvability for groups whose orders divide
the prescribed two-prime dimension. Both exponents are allowed to vanish
individually. -/
theorem exists_invertible_of_two_prime_dimension_of_solvable
    {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (nd : IsMugerNondegenerate C) (integral : IsIntegralFusion (C := C) ℂ)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 1 < p ^ a * q ^ b)
    (total : fusionGlobalFPDim (C := C) ℂ = (p ^ a * q ^ b : ℕ))
    (solv : ∀ (G : Type) [Group G] [Finite G], Nat.card G ∣ p ^ a * q ^ b → Group.IsSolvable G) :
    ∃ i : SimpleClass C, i ≠ fusionUnitClass ℂ ∧ IsTensorInvertible i.rep := by
  have alt : (∃ i : SimpleClass C, i ≠ fusionUnitClass ℂ ∧ IsTensorInvertible i.rep) ∨
      ∃ S : ClosedSimpleClasses ℂ C, ClosedSimpleClasses.trivial ℂ < S ∧ S ≤ S.centralizer := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := fun h => by simp [h,hb] at large
      exact invertible_or_symmetric_of_two_prime_dimension nd integral hq hp ha (total.trans (by rw [Nat.mul_comm (p^a) (q^b)]))
    · exact invertible_or_symmetric_of_two_prime_dimension nd integral hp hq hb total
  rcases alt with done | ⟨S, gt, sym⟩
  · exact done
  · apply exists_invertible_of_symmetric_character S gt sym total
    intro G _ _ _ d
    let := solv G d
    exact FiniteGroupRepresentations.exists_nonunit_characterLine G

end CatLib
