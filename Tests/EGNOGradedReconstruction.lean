/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:26:24 +08:00
-/
import CatLib.FusionCategory.Pointed.Classification

/-! EGNO 4.10.3 with the labelling fixed and no finiteness assumption on the group. -/

open CatLib CategoryTheory MonoidalCategory

universe u v

section
variable (k : Type u) [Field k] {C : Type v} [Category.{u} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {G : Type u} [Group G]

example (split : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X) (label : G ≃ SimpleClass C)
    (unit : Nonempty ((label 1).rep ≅ 𝟙_ C))
    (pair : ∀ g h : G, Nonempty ((label (g * h)).rep ≅ (label g).rep ⊗ (label h).rep)) :
    ∃ (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω) (E : TwistedGradedVec ω hω ≌ C),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      ∀ g : G, Nonempty (E.functor.obj (GradedVec.line k g) ≅ (label g).rep) :=
  PointedFusionCategory.reconstructWithLabels k split ss label unit pair

end

/-- Check the infinite cyclic group over a field that is not algebraically closed. -/
example :
    ∃ (ω : Multiplicative ℤ → Multiplicative ℤ → Multiplicative ℤ → ℚˣ)
      (hω : IsAssociatorCocycle ω) (E : TwistedGradedVec ω hω ≌ GradedVec ℚ (Multiplicative ℤ)),
      E.functor.Linear ℚ ∧ Nonempty E.functor.Monoidal ∧
      ∀ g, Nonempty (E.functor.obj (GradedVec.line ℚ g) ≅ GradedVec.line ℚ g) := by
  let G := Multiplicative ℤ
  let label := GradedVec.simpleClassEquiv ℚ (G := G)
  let rep (g : G) : (label g).rep ≅ GradedVec.line ℚ g := SimpleClass.repOfIso _
  have split : IsSplit ℚ (GradedVec ℚ G) := by
    intro X _
    obtain ⟨g, ⟨e⟩⟩ := GradedVec.line_iso_simple ℚ X
    exact bijective_algebraMap_end_of_iso e (GradedVec.line_scalars ℚ g)
  obtain ⟨ω, hω, E, lin, mon, lines⟩ := PointedFusionCategory.reconstructWithLabels ℚ
    split (GradedVec.semisimple ℚ) label ⟨rep 1 ≪≫ GradedVec.lineUnitIso ℚ G⟩
    (fun g h => ⟨rep (g * h) ≪≫ (GradedVec.lineTensorIso ℚ g h).symm ≪≫
      (rep g ⊗ᵢ rep h).symm⟩)
  exact ⟨ω, hω, E, lin, mon, fun g => ⟨(lines g).some ≪≫ rep g⟩⟩

#print axioms PointedFusionCategory.gradedPresentationWithLabels
#print axioms PointedFusionCategory.reconstructOnInverse
#print axioms PointedFusionCategory.reconstructWithLabels
#print axioms PointedFusionCategory.exists_twistedGradedEquivalence
