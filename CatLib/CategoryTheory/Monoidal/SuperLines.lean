/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:32:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.LineComplement
public import CatLib.CategoryTheory.Monoidal.OddLine

/-! # Recording the parity of the extracted summands

An even summand is a copy of the tensor unit, an odd summand a copy
of the odd line. Orthogonality survives further scalar extensions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits Functor.Monoidal Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C E : Type*} [Category* C] [Category* E] [MonoidalCategory C] [MonoidalCategory E]
  [Preadditive C] [Preadditive E] {X L R : C} {n : ℕ}

section
variable [SymmetricCategory C] [SymmetricCategory E]

/-- The image of an odd line under a braided additive tensor functor. -/
def OddLine.map (u : OddLine L) (F : C ⥤ E) [F.Braided] [F.Additive] :
    OddLine (F.obj L) where
  square := μIso F _ _ ≪≫ F.mapIso u.square ≪≫ (εIso F).symm
  sign := by
    apply (cancel_mono (μ F L L)).mp
    rw [← Functor.LaxBraided.braided, u.sign, F.map_neg, F.map_id,
      Preadditive.comp_neg,Category.comp_id,Preadditive.neg_comp,Category.id_comp]

/-- A splitting of the unit from the shifted object yields a splitting
of the odd line from the original object. -/
def OddLine.unshift (u : OddLine L) (p : Retract (𝟙_ C) (L ⊗ X)) : Retract L X :=
  ((Retract.ofIso (ρ_ L).symm).trans (p.map (tensorLeft L))).trans
    (Retract.ofIso ((α_ L L X).symm ≪≫ whiskerRightIso u.square X ≪≫ λ_ X))

end

namespace OrthogonalLines
variable {P : OrthogonalLines X n}

/-- Every line has one of the two prescribed parities. -/
def IsSuper (P : OrthogonalLines X n) (L : C) : Prop :=
  ∀ j, Nonempty (P.line j ≅ 𝟙_ C) ∨ Nonempty (P.line j ≅ L)

theorem IsSuper.map (h : P.IsSuper L) (F : C ⥤ E) [F.Monoidal] [F.Additive] :
    (P.map F).IsSuper (F.obj L) := by
  intro j
  rcases h j with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact Or.inl ⟨F.mapIso e ≪≫ (εIso F).symm⟩
  · exact Or.inr ⟨F.mapIso e⟩

theorem IsSuper.cons (h : P.IsSuper L) {K : C} (e : K ⊗ K ≅ 𝟙_ C) (p : Retract K X)
    (a : ∀ j, P.i j ≫ p.r = 0) (b : ∀ j, p.i ≫ P.p j = 0) (q : K = 𝟙_ C ∨ K = L) :
    (P.cons e p a b).IsSuper L := by
  intro j
  cases j using Fin.cases with
  | zero =>
    rcases q with rfl | rfl
    · exact Or.inl ⟨Iso.refl _⟩
    · exact Or.inr ⟨Iso.refl _⟩
  | succ j => exact h j

variable [SymmetricCategory C] [SymmetricCategory E]

/-- A splitting step on the complementary summand adds one line after
the scalar extension F. -/
theorem IsSuper.extend (h : P.IsSuper L) (u : OddLine L) (p : Retract R X)
    (a : ∀ j, P.i j ≫ p.r = 0) (b : ∀ j, p.i ≫ P.p j = 0)
    (F : C ⥤ E) [F.Braided] [F.Additive]
    (q : Nonempty (Retract (𝟙_ E) (F.obj R)) ∨
      Nonempty (Retract (𝟙_ E) (F.obj (L ⊗ R)))) :
    ∃ D : OrthogonalLines (F.obj X) (n+1), D.IsSuper (F.obj L) := by
  obtain ⟨K,e,w,t⟩ : ∃ (K : E) (_ : K ⊗ K ≅ 𝟙_ E) (_ : Retract K (F.obj R)),
      K = 𝟙_ E ∨ K = F.obj L := by
    rcases q with ⟨⟨r⟩⟩ | ⟨⟨r⟩⟩
    · exact ⟨_,λ_ _,r,Or.inl rfl⟩
    · exact ⟨_,(u.map F).square,(u.map F).unshift
        (r.trans (Retract.ofIso (μIso F L R).symm)),Or.inr rfl⟩
  let r := w.trans (p.map F)
  have A (j) : (P.map F).i j ≫ r.r = 0 := by
    change F.map (P.i j) ≫ F.map p.r ≫ w.r = 0
    rw [← Category.assoc,← F.map_comp,a,F.map_zero,zero_comp]
  have B (j) : r.i ≫ (P.map F).p j = 0 := by
    change (w.i ≫ F.map p.i) ≫ F.map (P.p j) = 0
    rw [Category.assoc,← F.map_comp,b,F.map_zero,comp_zero]
  exact ⟨_, (h.map F).cons e r A B t⟩

end OrthogonalLines
end CatLib
