/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Infinity.CofinalOpposite
public import CatLib.HigherCategory.Infinity.Descent.TerminalArrows
public import CatLib.HigherCategory.SimplicialSet.ComponentSubcomplex

@[expose] public section
/-! # Mapping complexes into right fibrations and composites of cofinal maps -/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CatLib.HigherCategory.Cofinal

variable {S T U X P : SSet.{u}}

/-- For a right fibration `q : X ⟶ T` and any `h : B ⟶ T` the simplicial set of maps from `B` to
`X` over `T` is a Kan complex. -/
theorem kanComplex_mapOver {q : X ⟶ T} (hq : InfinityCat.IsRightFibration q) {B : SSet.{u}}
    (h : B ⟶ T) :
    SSet.KanComplex (mapOver h q) := by
  have := hq.leftFibrations_opFunctor.kanComplex_mapOver (opFunctor.map h)
  obtain ⟨φ, -⟩ := exists_mapOverOpIso h q (j' := opFunctor.map h) rfl
  have : SSet.KanComplex (mapOver h q).op := HigherCat.kanComplex_of_isIso φ.hom
  have : SSet.KanComplex (mapOver h q).op.op := kanComplex_op
  exact @HigherCat.kanComplex_of_isIso _ _ (opFunctorCompOpFunctorIso.app (mapOver h q)).inv _
    ‹SSet.KanComplex (mapOver h q).op.op›

/-- A base change of a right fibration is a right fibration. -/
theorem isRightFibration_of_isPullback {π : P ⟶ T} {g : P ⟶ X} {q : X ⟶ U} {t : T ⟶ U}
    (sq : IsPullback g π q t) (hq : InfinityCat.IsRightFibration q) :
    InfinityCat.IsRightFibration π :=
  (isRightFibration_iff_rlp π).2
    (MorphismProperty.of_isPullback sq ((isRightFibration_iff_rlp q).1 hq))

/-- The maps over `T` into a base change of `q : X ⟶ U` along `t : T ⟶ U` are the maps over `U`
into `q`. -/
def mapOverPullbackIso {π : P ⟶ T} {g : P ⟶ X} {q : X ⟶ U} {t : T ⟶ U}
    (sq : IsPullback g π q t) (p : S ⟶ T) {p' : S ⟶ U} (hp : p ≫ t = p') :
    mapOver p π ≅ mapOver p' q where
  hom :=
    { app := fun n => ↾fun h => ⟨h.1 ≫ g, by
        rw [Category.assoc, sq.w, reassoc_of% h.2, hp]⟩
      naturality := fun n m φ => by
        refine ConcreteCategory.hom_ext _ _ fun h => Subtype.ext ?_
        exact Category.assoc _ _ _ }
  inv :=
    { app := fun n => ↾fun h => ⟨sq.lift h.1 (fst S _ ≫ p) (by
        rw [h.2, Category.assoc, hp]), sq.lift_snd _ _ _⟩
      naturality := fun n m φ => by
        refine ConcreteCategory.hom_ext _ _ fun h => Subtype.ext (sq.hom_ext ?_ ?_)
        · refine (sq.lift_fst _ _ _).trans ?_
          change _ = ((S ◁ SSet.stdSimplex.map φ.unop) ≫ sq.lift h.1 _ _) ≫ g
          rw [Category.assoc, sq.lift_fst]
          rfl
        · refine (sq.lift_snd _ _ _).trans ?_
          change _ = ((S ◁ SSet.stdSimplex.map φ.unop) ≫ sq.lift h.1 _ _) ≫ π
          rw [Category.assoc, sq.lift_snd, whiskerLeft_fst_assoc] }
  hom_inv_id := by
    ext n h
    refine Subtype.ext (sq.hom_ext ?_ ?_)
    · exact sq.lift_fst _ _ _
    · exact (sq.lift_snd _ _ _).trans h.2.symm
  inv_hom_id := by
    ext n h
    exact Subtype.ext (sq.lift_fst _ _ _)

/-- If `p : S ⟶ T` is cofinal then, for a right fibration `q : X ⟶ U` and a map `t : T ⟶ U`,
composition with `p` is a homotopy equivalence `Map_U(T, X) ⟶ Map_U(S, X)`. -/
theorem isHomotopyEquivalence_precomp {p : S ⟶ T} (hp : IsCofinal p) (t : T ⟶ U) {q : X ⟶ U}
    (hq : InfinityCat.IsRightFibration q) :
    IsHomotopyEquivalence (mapOver.precomp p rfl q : mapOver t q ⟶ mapOver (p ≫ t) q) := by
  have sq := IsPullback.of_hasPullback q t
  refine (hp _ _ (isRightFibration_of_isPullback sq hq)).of_arrow_iso
    (mapOverPullbackIso sq (𝟙 T) (Category.id_comp t)) (mapOverPullbackIso sq p rfl) ?_
  ext n h
  exact Subtype.ext (Category.assoc _ _ _)

/-- Let `p : S ⟶ T` be cofinal. Then the composite `p ≫ p'` is cofinal exactly when `p'` is. -/
theorem isCofinal_comp_iff {p : S ⟶ T} (hp : IsCofinal p) (p' : T ⟶ U) :
    IsCofinal (p ≫ p') ↔ IsCofinal p' := by
  refine forall_congr' fun X => forall_congr' fun q => imp_congr_right fun hq => ?_
  have := kanComplex_mapOver hq (𝟙 U)
  have := kanComplex_mapOver hq p'
  have := kanComplex_mapOver hq (p ≫ p')
  have hw := (isHomotopyEquivalence_precomp hp p' hq).isWeakEquivalence
  rw [← mapOver.restrict_comp_precomp p p' q]
  exact ⟨fun h => isHomotopyEquivalence_of_isWeakEquivalence (hw.of_comp_right h.isWeakEquivalence),
    fun h => isHomotopyEquivalence_of_isWeakEquivalence (h.isWeakEquivalence.comp hw)⟩

/-- A composite of cofinal maps is cofinal. -/
theorem isCofinal_comp {p : S ⟶ T} (hp : IsCofinal p) {p' : T ⟶ U} (hp' : IsCofinal p') :
    IsCofinal (p ≫ p') :=
  (isCofinal_comp_iff hp p').2 hp'

/-- A composite of right cofinal maps is right cofinal. -/
theorem isRightCofinal_comp {p : S ⟶ T} (hp : IsRightCofinal p) {p' : T ⟶ U}
    (hp' : IsRightCofinal p') : IsRightCofinal (p ≫ p') := by
  have h : IsCofinal (opFunctor.map p ≫ opFunctor.map p') := isCofinal_comp hp hp'
  rwa [← Functor.map_comp] at h

/-- A right fibration over a Kan complex is a left fibration. -/
theorem leftFibrations_of_isRightFibration [SSet.KanComplex T] {q : X ⟶ T}
    (hq : InfinityCat.IsRightFibration q) : SSet.leftFibrations q := by
  have : SSet.KanComplex T.op := kanComplex_op
  have hop : HomotopicalAlgebra.Fibration (opFunctor.map q) :=
    hq.leftFibrations_opFunctor.fibration_of_kanComplex
  have h : InfinityCat.IsRightFibration (opFunctor.map q) := fun n i hi σ₀ τ h => by
    have := (modelCategoryQuillen.fibration_iff _).1 hop _
      (modelCategoryQuillen.horn_ι_mem_J (n + 1) i)
    have sq : CommSq σ₀ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (opFunctor.map q) τ :=
      ⟨h⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  have : SSet.leftFibrations.{u}.IsStableUnderBaseChange :=
    MorphismProperty.rlp_isStableUnderBaseChange _
  refine (MorphismProperty.arrow_mk_iso_iff SSet.leftFibrations ?_).1 h.leftFibrations_opFunctor
  exact Arrow.isoMk (opFunctorCompOpFunctorIso.app X) (opFunctorCompOpFunctorIso.app T)
    (opFunctorCompOpFunctorIso.hom.naturality q).symm

/-- A right cofinal map to a Kan complex is left cofinal. -/
theorem isLeftCofinal_of_isRightCofinal [SSet.KanComplex T] {p : S ⟶ T} (hp : IsRightCofinal p) :
    IsLeftCofinal p :=
  fun _ _ hq => hp.isHomotopyEquivalence_restrict (leftFibrations_of_isRightFibration hq)

end CatLib.HigherCategory.Cofinal
