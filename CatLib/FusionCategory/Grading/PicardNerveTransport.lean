/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:32:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardNerveLabels
public import CatLib.FusionCategory.Morita.BrauerPicardChangeScale
public import CatLib.AlgebraicTopology.CategoricalGroup.SimplexDiagram

/-! # Comparison with normalized sectors on every labelled simplex
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

open CategoricalGroup MonoidalSimplex
attribute [local instance] positiveMonoidal
variable (nd : IsMugerNondegenerate C) {B : Type*} [Category* B] [MonoidalCategory B]
    (F : B ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F] {n : ℕ}
local notation "Δ" => pentagon k C
local notation "Ω" => BrauerPicard.pentagon k C

variable {nd F}

/-- Choose a module equivalence representing a given edge label. -/
def labelEquivalence {M N : PicardModule k C} (v : M ⟶ N) :
    BimoduleCategoryEquivalence C C (normalizedPiece M).carrier N.fusionBimodule.carrier :=
  (normalizedPieceEquiv M).trans (M.bimoduleEquivalence N (ofEquivalence_surjective v).choose)

/-- The three simultaneous edge changes preserve the entire balanced product. -/
theorem CarriesTriangle.productMap {X Y Z : B} {M N L : PicardModule k C}
    {v : X ⊗ Y ⟶ Z} {t : Pairing M N L}
    {e : F.obj X ⟶ M} {d : F.obj Y ⟶ N} {a : F.obj Z ⟶ L}
    (h : CarriesTriangle nd F v t e d a) :
    ((nerveProducts nd F).pairing v).IsProductMap t.val
      (labelEquivalence e) (labelEquivalence d) (labelEquivalence a) := by
  let := monoidal k C nd
  refine (normalizedTriangle_map nd _ _ _ _).trans ?_
  apply (isProductMap_iff_sectorHom nd (trianglePairing nd _) t _ _ _).mpr
  rw [sectorHom_trianglePairing, (ofEquivalence_surjective e).choose_spec,
    (ofEquivalence_surjective d).choose_spec, (ofEquivalence_surjective a).choose_spec]
  exact h

namespace LabelledSimplex
variable (y : LabelledSimplex nd F n)

/-- Forget the positive action, retaining every actual triangle and cell. -/
abbrev underlying :=
  (forgetProducts k C).simplex Ω y.source

/-- The comparison on the diagram indexed by the vertex order.
Its pullback intertwines all the tetrahedra. -/
def comparison : BrauerPicard.Comparison ((nerveProducts nd F).frame y.base).asDiagram
    y.underlying.asDiagram where
  J f := labelEquivalence (y.name (leOfHom f))
  change {_ _ _} {f g _} _ :=
    let e := (y.square (leOfHom f) (leOfHom g)).productMap
    ⟨e.choose,e.choose_spec⟩

/-- The resulting coherent simplex over the normalized frame. -/
def normalize : (nerveProducts nd F).Lift Ω n :=
  ⟨y.base,y.comparison.pull.simplex (𝟭 (Fin (n+1))),rfl⟩

theorem normalize_face (y : LabelledSimplex nd F (n+1)) (i : Fin (n+2)) :
    (y.face i).normalize = y.normalize.face i := rfl

theorem normalize_scale (y : LabelledSimplex nd F 3) (z : kˣ) :
    (y.scale z).normalize = y.normalize.scale z := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Subtype.ext
  apply Pentagon.Simplex.toPre_injective
  refine PreSimplex.ext' rfl fun {i j l m} p q r => heq_of_eq ?_
  let j' := y.comparison
  let w := y.underlying.tetrahedron p q r
  exact BrauerPicard.Cell.pull_smul
    (j'.change (show homOfLE p ≫ homOfLE q = homOfLE (p.trans q) from rfl))
    (j'.change (show homOfLE (p.trans q) ≫ homOfLE r = homOfLE ((p.trans q).trans r) from rfl))
    (j'.change (show homOfLE q ≫ homOfLE r = homOfLE (q.trans r) from rfl))
    (j'.change (show homOfLE p ≫ homOfLE (q.trans r) = homOfLE (p.trans (q.trans r)) from rfl))
    w (Pentagon.topChange z i j l m)

end LabelledSimplex

/-- Transgression on a normalized frame gives transgression on all
labelled sectors, including every choice of products. -/
theorem isFourthKInvariant_of_normalized {κ : FourthCohomology B kˣ}
    (h : (nerveProducts nd F).IsFourthKInvariant Ω κ) : IsFourthKInvariant nd F κ := by
  obtain ⟨ω,c,u,a,b,e⟩ := h
  refine ⟨ω,c,fun y => u y.normalize,a,fun y => ?_,fun y z => ?_⟩
  · exact b y.normalize
  exact (congrArg u (y.normalize_scale z)).trans (e _ _)

end CatLib.PicardModule
