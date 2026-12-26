/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.HigherCategory.Quasicategory.Sifted
public import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Op
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

@[expose] public section
/-! # Right fibrations and right anodyne maps -/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Limits Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

/-- The right fibrations, as a class of maps. -/
def rightFibrations_o : MorphismProperty SSet.{u} := fun _ _ q ↦ IsRightFibration_o q

/-- A map is right anodyne if it lifts on the left against the right fibrations. -/
def rightAnodyne : MorphismProperty SSet.{u} := rightFibrations_o.llp
deriving MorphismProperty.IsMultiplicative, MorphismProperty.RespectsIso,
  MorphismProperty.IsStableUnderCobaseChange, MorphismProperty.IsStableUnderTransfiniteComposition,
  MorphismProperty.IsStableUnderCoproducts, MorphismProperty.IsStableUnderRetracts

lemma rightAnodyne_horn {n : ℕ} {i : Fin (n + 2)} (hi : i ≠ 0) :
    rightAnodyne.{u} Λ[n + 1, i].ι :=
  fun _ _ _ hq ↦ hq n i (Fin.pos_iff_ne_zero.2 hi)

/-- A regular pairing which never uses an initial horn gives a right anodyne inclusion. -/
lemma Subcomplex.Pairing.rightAnodyne {X : SSet.{u}} {A : X.Subcomplex} (P : A.Pairing)
    [P.IsRegular]
    (hP : ∀ (x : P.II) {d : ℕ} (hd : x.1.dim = d), (P.isUniquelyCodimOneFace x).index hd ≠ 0) :
    SSet.rightAnodyne A.ι :=
  MorphismProperty.transfiniteCompositionsOfShape_le _ _ _
    ⟨P.rankFunction.relativeCellComplex.toTransfiniteCompositionOfShape, fun j hj ↦ by
      refine (?_ : (_ : MorphismProperty _) ≤ _ ) _
        (P.rankFunction.relativeCellComplex.attachCells j hj).pushouts_coproducts
      simp only [MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]
      rintro _ _ _ ⟨c⟩
      exact rightAnodyne_horn (hP c.s rfl)⟩

lemma Subcomplex.Pairing.ofIso_index_ne_zero {X Y : SSet.{u}} {A : X.Subcomplex}
    {B : Y.Subcomplex} (P : A.Pairing) [P.IsProper] (e : Y ≅ X) (hA : A.preimage e.hom = B)
    (h : ∀ (x : P.II) {d : ℕ} (hd : x.1.dim = d), (P.isUniquelyCodimOneFace x).index hd ≠ 0)
    (x : (P.ofIso e hA).II) {d : ℕ} (hd : x.1.dim = d) :
    ((P.ofIso e hA).isUniquelyCodimOneFace x).index hd ≠ 0 := by
  obtain ⟨b, hb⟩ := x
  obtain ⟨a, rfl⟩ := (Subcomplex.N.orderIsoOfIso e hA).symm.surjective b
  simp only [ofIso_II, Set.mem_preimage, OrderIso.apply_symm_apply] at hb
  simpa only [P.ofIso_index e hA ⟨a, hb⟩ hd] using h ⟨a, hb⟩ hd

lemma Subcomplex.Pairing.op_index {X : SSet.{u}} {A : X.Subcomplex} (P : A.Pairing) [P.IsProper]
    (x : P.op.II) {d : ℕ} (hd : x.1.dim = d) :
    (P.op.isUniquelyCodimOneFace x).index hd =
      ((P.isUniquelyCodimOneFace ⟨_, x.2⟩).index hd).rev := by
  obtain ⟨⟨y, hy⟩, rfl⟩ : ∃ y : P.II, x = ⟨Subcomplex.N.opEquiv.symm y.1, y.2⟩ :=
    ⟨⟨_, x.2⟩, rfl⟩
  symm
  rw [← (P.op.isUniquelyCodimOneFace _).δ_eq_iff hd]
  subst hd
  simpa [S.cast] using! (P.isUniquelyCodimOneFace ⟨y, hy⟩).δ_index rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma Subcomplex.PairingCore.index_ne_last {X : SSet.{u}} {A : X.Subcomplex} (h : A.PairingCore)
    [h.IsProper] (hs : ∀ s, h.index s ≠ Fin.last _) (x : h.pairing.II) {d : ℕ}
    (hd : x.1.dim = d) : (h.pairing.isUniquelyCodimOneFace x).index hd ≠ Fin.last _ := by
  obtain ⟨s, rfl⟩ := h.equivII.surjective x
  subst hd
  simpa using hs s

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency.types false in
lemma prodStdSimplex.rightAnodyne_unionProd (n : ℕ) :
    SSet.rightAnodyne (Subcomplex.unionProd.{u} Λ[1, Fin.last 1] ∂Δ[n]).ι := by
  let P := (pairingCore.{u} (0 : Fin 1) n).pairing
  let e : Δ[1] ⊗ Δ[n] ≅ (Δ[1] ⊗ Δ[n] : SSet.{u}).op :=
    ((stdSimplex.opIso _).symm ⊗ᵢ (stdSimplex.opIso _).symm) ≪≫
        Functor.Monoidal.μIso opFunctor _ _
  have hA : (Subcomplex.unionProd.{u} Λ[1, (0 : Fin 1).castSucc] ∂Δ[n]).op.preimage e.hom =
      Subcomplex.unionProd Λ[1, Fin.last 1] ∂Δ[n] := by
    dsimp [e]
    rw [Subcomplex.preimage_comp, Subcomplex.preimage_op_unionProd,
      Subcomplex.preimage_unionProd, op_boundary, op_horn, Fin.rev_zero]
    rfl
  refine (P.op.ofIso e hA).rightAnodyne (Subcomplex.Pairing.ofIso_index_ne_zero P.op e hA ?_)
  have key : ∀ (y : P.II) {d : ℕ} (hy : y.1.dim = d),
      (P.isUniquelyCodimOneFace y).index hy ≠ Fin.last _ := by
    exact (pairingCore.{u} (0 : Fin 1) n).index_ne_last fun s ↦ Fin.castSucc_ne_last s.index
  rintro ⟨b, hb⟩ d hd
  rw [Subcomplex.Pairing.op_index]
  intro h
  have h' := congrArg Fin.rev h
  rw [Fin.rev_rev, Fin.rev_zero] at h'
  exact key _ _ h'

/-- The product of the endpoint `1` of the interval with any inclusion is right anodyne. -/
lemma rightAnodyne_unionProd_endpoint {Y : SSet.{u}} (A : Y.Subcomplex) :
    rightAnodyne (A.unionProd (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex)).ι := by
  have key : rightAnodyne ((Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd A).ι := by
    intro E B p hp
    let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom
      (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex).ι p
    have := internalHomAdjunction₂.hasLiftingProperty_iff
      (Subcomplex.unionProd.pushoutObjObj (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex) A) sq₁₃
    rw [Subcomplex.unionProd.pushoutObjObj_ι] at this
    refine this.2 ?_
    suffices (MorphismProperty.monomorphisms _).rlp sq₁₃.π from this _ inferInstance
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (internalHomAdjunction₂.hasLiftingProperty_iff
      (Subcomplex.unionProd.pushoutObjObj (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex) ∂Δ[n])
      sq₁₃).1 (prodStdSimplex.rightAnodyne_unionProd n _ hp)
  refine (rightAnodyne.arrow_mk_iso_iff ?_).1 key
  exact Arrow.isoMk (Subcomplex.unionProd.symmIso _ _) (β_ _ _) rfl

/-- An inclusion is right anodyne if a deformation of the identity pushes the ambient simplicial set
into it at time `1` and preserves it at all times. -/
lemma rightAnodyne_of_deformation {D : SSet.{u}} (C : D.Subcomplex) (H : D ⊗ Δ[1] ⟶ D)
    (h₀ : ι₀ ≫ H = 𝟙 D) (h : C.unionProd Λ[1, Fin.last 1] ≤ C.preimage H) :
    rightAnodyne C.ι := by
  refine MorphismProperty.of_retract (P := rightAnodyne) ?_ (rightAnodyne_unionProd_endpoint C)
  exact
    { i := Arrow.homMk (u := Subfunctor.lift (C.ι ≫ ι₀) (by
          rintro m - ⟨x, rfl⟩
          exact Or.inr ⟨x.2, trivial⟩)) (v := ι₀) rfl
      r := Arrow.homMk (u := Subfunctor.lift ((C.unionProd Λ[1, Fin.last 1]).ι ≫ H) (by
          rintro m - ⟨x, rfl⟩
          exact h _ x.2)) (v := H) rfl
      retract := by
        ext : 1
        · apply (cancel_mono C.ι).1
          exact (Category.assoc _ _ _).trans ((C.ι ≫= h₀).trans (Category.comp_id _))
        · exact h₀ }

section Sections

variable {S S' T X W : SSet.{u}}

lemma curry_fst_comp (p : S ⟶ T) : curry (fst S W ≫ p) = const (homVertex_o p) := by
  have h : yonedaEquiv.symm (homVertex_o p) = const (homVertex_o p) :=
    yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (by simp [yonedaEquiv_const]))
  rw [← CartesianMonoidalCategory.whiskerLeft_fst_assoc S (stdSimplex.isTerminalObj₀.from W) p,
    curry_natural_left, ← comp_const (stdSimplex.isTerminalObj₀.from W) (homVertex_o p), ← h,
    homVertex_o, Equiv.symm_apply_apply]

lemma sectionSpace_o.uncurry_ι_comp {p : S ⟶ T} {q : X ⟶ T} (φ : W ⟶ sectionSpace_o p q) :
    uncurry (φ ≫ (sectionSpace_o p q).ι) ≫ q = fst S W ≫ p := by
  apply curry_injective
  rw [curry_natural_right, curry_uncurry, curry_fst_comp]
  ext m x
  exact (φ.app m x).2

/-- The map into the simplicial set of sections given by a map over the base. -/
noncomputable def sectionSpace_o.liftHom {p : S ⟶ T} {q : X ⟶ T} (ψ : S ⊗ W ⟶ X)
    (h : ψ ≫ q = fst S W ≫ p) : W ⟶ sectionSpace_o p q :=
  Subfunctor.lift (curry ψ) (by
    rintro m - ⟨x, rfl⟩
    change (curry ψ ≫ (ihom S).map q).app m x = _
    rw [← curry_natural_right, h, curry_fst_comp]
    rfl)

lemma sectionSpace_o.uncurry_restrict (i : S' ⟶ S) {p : S ⟶ T} {q : X ⟶ T}
    (φ : W ⟶ sectionSpace_o p q) :
    uncurry ((φ ≫ sectionSpace_o.restrict i p q) ≫ (sectionSpace_o (i ≫ p) q).ι) =
      i ▷ W ≫ uncurry (φ ≫ (sectionSpace_o p q).ι) := by
  rw [← uncurry_pre_app, Category.assoc, Category.assoc]
  rfl

end Sections

end SSet
