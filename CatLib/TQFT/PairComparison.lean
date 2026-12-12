module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness

/-!
# Extending isomorphisms across a dual pair

Let `F,G : C ⥤ D` be strong monoidal and `X ⊣ Y` an exact pairing in `C`.
An isomorphism `e : F.obj X ≅ G.obj X` determines a unique comparison
`d : F.obj Y ≅ G.obj Y` preserving the cap. Preserving the cup is equivalent.
The comparison uses the two transported pairings, so neither category
needs a global choice of duals. See EGNO, *Tensor Categories*, §2.10.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal
namespace CatLib.MonoidalComparison
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- A single evaluation square determines the comparison of right duals.
Transposing `d ▷ X ≫ cap q` recovers the underlying arrow `d`. -/
theorem rightDualIso_unique_of_evaluation {X Y Z : C} (p : ExactPairing X Y)
    (q : ExactPairing X Z) (d : Y ≅ Z)
    (h : d.hom ▷ X ≫ q.evaluation' = p.evaluation') : d = rightDualIso p q := by
  let H : HasRightDual X := { rightDual := Z, exact := q }
  let E := @tensorRightHomEquiv C _ _ Y X Z (𝟙_ C) q
  have transpose (f : Y ⟶ Z) : E (f ▷ X ≫ q.evaluation') = f ≫ (λ_ Z).inv :=
    @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X Y H f
  apply Iso.ext
  apply (cancel_mono (λ_ Z).inv).mp
  rw [← transpose, ← transpose, h, rightDualIso_evaluation]

variable (F G : C ⥤ D) [F.Monoidal] [G.Monoidal] {X Y : C}
    (p : ExactPairing X Y) (e : F.obj X ≅ G.obj X)

/-- The comparison `F(Y) ≅ G(Y)` of right duals of `F(X)` after pulling
the image pairing under `G` back along `e`. -/
def dualIso : F.obj Y ≅ G.obj Y :=
  let := p
  let := mapExactPairing G X Y
  rightDualIso (mapExactPairing F X Y) (exactPairingCongrLeft e)

/-- The cap square characterizes the unique extension `d` of `e`. The
identification of the two images of the unit is `(εIso F).inv ≫ ε G`. -/
theorem eq_dualIso_iff_cap (d : F.obj Y ≅ G.obj Y) :
    d = dualIso F G p e ↔
      μ F Y X ≫ F.map p.evaluation' ≫ (εIso F).inv ≫ ε G =
        (d.hom ⊗ₘ e.hom) ≫ μ G Y X ≫ G.map p.evaluation' := by
  let := p
  let := mapExactPairing G X Y
  let A := mapExactPairing F X Y
  let B : ExactPairing (F.obj X) (G.obj Y) := exactPairingCongrLeft e
  have cap_iff : d = dualIso F G p e ↔ d.hom ▷ F.obj X ≫ B.evaluation' = A.evaluation' :=
    ⟨fun h => h.symm ▸ rightDualIso_evaluation A B, rightDualIso_unique_of_evaluation A B d⟩
  rw [cap_iff]
  change d.hom ▷ F.obj X ≫ G.obj Y ◁ e.hom ≫ μ G Y X ≫ G.map p.evaluation' ≫ η G =
    μ F Y X ≫ F.map p.evaluation' ≫ η F ↔ _
  conv_rhs => rw [← cancel_mono (η G)]
  simp only [MonoidalCategory.tensorHom_def, εIso_inv, Category.assoc, ε_η, Category.comp_id]
  exact eq_comm

/-- The cup square also characterizes `d`. It compares the two maps
`F(𝟙) ⟶ G(X ⊗ Y)` built from the cup and the tensor comparisons. -/
theorem eq_dualIso_iff_cup (d : F.obj Y ≅ G.obj Y) :
    d = dualIso F G p e ↔
      F.map p.coevaluation' ≫ (μIso F X Y).inv ≫ (e.hom ⊗ₘ d.hom) ≫ μ G X Y =
        (εIso F).inv ≫ ε G ≫ G.map p.coevaluation' := by
  let := p
  let := mapExactPairing G X Y
  let A := mapExactPairing F X Y
  let B : ExactPairing (F.obj X) (G.obj Y) := exactPairingCongrLeft e
  have cup_iff : d = dualIso F G p e ↔ A.coevaluation' ≫ F.obj X ◁ d.hom = B.coevaluation' :=
    ⟨fun h => h.symm ▸ rightDualIso_coevaluation A B, rightDualIso_unique A B d⟩
  rw [cup_iff]
  change (ε F ≫ F.map p.coevaluation' ≫ δ F X Y) ≫ F.obj X ◁ d.hom =
    (ε G ≫ G.map p.coevaluation' ≫ δ G X Y) ≫ e.inv ▷ G.obj Y ↔ _
  conv_lhs => rw [← cancel_mono (e.hom ▷ G.obj Y)]
  conv_rhs => rw [← cancel_epi (ε F), ← cancel_mono (δ G X Y)]
  simp only [tensorHom_def', μIso_inv, εIso_inv, Category.assoc, inv_hom_whiskerRight,
    Category.comp_id, ε_η_assoc, μ_δ]

/-- The induced isomorphism on the second object intertwines the two caps. -/
theorem dualIso_cap :
    μ F Y X ≫ F.map p.evaluation' ≫ (εIso F).inv ≫ ε G =
      ((dualIso F G p e).hom ⊗ₘ e.hom) ≫ μ G Y X ≫ G.map p.evaluation' :=
  (eq_dualIso_iff_cap F G p e _).mp rfl

/-- The induced isomorphism on the second object intertwines the two cups. -/
theorem dualIso_cup :
    F.map p.coevaluation' ≫ (μIso F X Y).inv ≫ (e.hom ⊗ₘ (dualIso F G p e).hom) ≫ μ G X Y =
      (εIso F).inv ≫ ε G ≫ G.map p.coevaluation' :=
  (eq_dualIso_iff_cup F G p e _).mp rfl

/-- For arbitrary isomorphisms `e,d`, the cap square implies the cup square. -/
theorem cup_of_cap (d : F.obj Y ≅ G.obj Y)
    (h : μ F Y X ≫ F.map p.evaluation' ≫ (εIso F).inv ≫ ε G =
      (d.hom ⊗ₘ e.hom) ≫ μ G Y X ≫ G.map p.evaluation') :
    F.map p.coevaluation' ≫ (μIso F X Y).inv ≫ (e.hom ⊗ₘ d.hom) ≫ μ G X Y =
      (εIso F).inv ≫ ε G ≫ G.map p.coevaluation' :=
  (eq_dualIso_iff_cup F G p e d).mp ((eq_dualIso_iff_cap F G p e d).mpr h)

end CatLib.MonoidalComparison
