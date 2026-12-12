import CatLib.TQFT.PairComparison
import CatLib.TQFT.Presented

/-! # Extending comparisons of colors to reversed words -/

noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
open CatLib.MonoidalComparison CatLib.TQFT

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

section
variable (F G : C ⥤ D) [F.Monoidal] [G.Monoidal] {X Y : C}
    (p : ExactPairing X Y) (e : F.obj X ≅ G.obj X)

-- The cap determines the comparison, with no global choice of duals in `C` or `D`.
example : ∃! d : F.obj Y ≅ G.obj Y,
    μ F Y X ≫ F.map p.evaluation' ≫ (εIso F).inv ≫ ε G =
      (d.hom ⊗ₘ e.hom) ≫ μ G Y X ≫ G.map p.evaluation' :=
  ⟨dualIso F G p e, dualIso_cap F G p e, fun d => (eq_dualIso_iff_cap F G p e d).mpr⟩

-- An unchanged color gives an unchanged dual.
example : dualIso F F p (Iso.refl (F.obj X)) = Iso.refl (F.obj Y) := by
  symm
  apply (eq_dualIso_iff_cap F F p _ _).mpr
  simp

-- Either of the two bend equations suffices.
example (d : F.obj Y ≅ G.obj Y)
    (h : F.map p.coevaluation' ≫ (μIso F X Y).inv ≫ (e.hom ⊗ₘ d.hom) ≫ μ G X Y =
      (εIso F).inv ≫ ε G ≫ G.map p.coevaluation') :
    μ F Y X ≫ F.map p.evaluation' ≫ (εIso F).inv ≫ ε G =
      (d.hom ⊗ₘ e.hom) ≫ μ G Y X ≫ G.map p.evaluation' :=
  (eq_dualIso_iff_cap F G p e d).mp ((eq_dualIso_iff_cup F G p e d).mpr h)

end

open Presented
variable {ι : Type*} {Q : Word ι → Word ι → Type*} {R : Planar.Rules Q}
  (F G : Presented R ⥤ D) [F.Monoidal] [G.Monoidal]

-- Apply the cap test to the actual bends of a presentation with arbitrary relations.
example (X : Word ι) (e : F.obj ⟨X⟩ ≅ G.obj ⟨X⟩)
    (d : F.obj ⟨X.reverse⟩ ≅ G.obj ⟨X.reverse⟩)
    (h : μ F ⟨X.reverse⟩ ⟨X⟩ ≫ F.map (ofDiagram R (.cap X)) ≫ (εIso F).inv ≫ ε G =
      (d.hom ⊗ₘ e.hom) ≫ μ G ⟨X.reverse⟩ ⟨X⟩ ≫ G.map (ofDiagram R (.cap X))) :
    F.map (ofDiagram R (.cup X)) ≫ (μIso F ⟨X⟩ ⟨X.reverse⟩).inv ≫
      (e.hom ⊗ₘ d.hom) ≫ μ G ⟨X⟩ ⟨X.reverse⟩ =
      (εIso F).inv ≫ ε G ≫ G.map (ofDiagram R (.cup X)) :=
  cup_of_cap F G (bends R ⟨X⟩) e d h

#print axioms rightDualIso_unique_of_evaluation
#print axioms dualIso
#print axioms eq_dualIso_iff_cap
#print axioms eq_dualIso_iff_cup
#print axioms dualIso_cap
#print axioms dualIso_cup
#print axioms cup_of_cap
