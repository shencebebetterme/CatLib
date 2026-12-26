/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Infinity.LeftAnodyne
public import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Presentable.Basic
public import Mathlib.CategoryTheory.Presentable.Limits
public import Mathlib.CategoryTheory.SmallObject.Basic

@[expose] public section
/-! # Reflection of left fibrations onto the ones local for a set of maps -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  MorphismProperty

noncomputable section

namespace InfinityCat.LeftLocalization

open SSet

variable {S : SSet.{u}} {X Y : Over S}

/-- Restriction of maps over `S` along a map over `S`. -/
abbrev restr (j : X ⟶ Y) (V : Over S) : mapOver Y.hom V.hom ⟶ mapOver X.hom V.hom :=
  mapOver.precomp j.left (Over.w j) V.hom

/-- Restriction along `j` lifts against `a` as soon as the evident extension problems over `S`
have solutions. -/
theorem hasLiftingProperty_restr (j : X ⟶ Y) (V : Over S) {P Q : SSet.{u}} (a : P ⟶ Q)
    (h : ∀ (u : Y.left ⊗ P ⟶ V.left) (v : X.left ⊗ Q ⟶ V.left), u ≫ V.hom = fst _ _ ≫ Y.hom →
      v ≫ V.hom = fst _ _ ≫ X.hom → (j.left ▷ P) ≫ u = (X.left ◁ a) ≫ v →
      ∃ w : Y.left ⊗ Q ⟶ V.left, w ≫ V.hom = fst _ _ ≫ Y.hom ∧ (Y.left ◁ a) ≫ w = u ∧
        (j.left ▷ Q) ≫ w = v) :
    HasLiftingProperty a (restr j V) := by
  refine ⟨fun {top bot} sq => ?_⟩
  have hu : ((Y.left ◁ top) ≫ mapOver.ev Y.hom V.hom) ≫ V.hom = fst _ _ ≫ Y.hom := by
    rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
  have hv : ((X.left ◁ bot) ≫ mapOver.ev X.hom V.hom) ≫ V.hom = fst _ _ ≫ X.hom := by
    rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
  obtain ⟨w, hw, hwu, hwv⟩ := h _ _ hu hv (by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← sq.w, MonoidalCategory.whiskerLeft_comp_assoc,
      mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc])
  refine ⟨⟨⟨mapOver.curry Y.hom V.hom w hw, ?_, ?_⟩⟩⟩
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev, hwu]
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, hwv]

/-- Restriction along `j` is a trivial fibration on maps into `V`. -/
def Restricts (j : X ⟶ Y) (V : Over S) : Prop :=
  (MorphismProperty.monomorphisms SSet.{u}).rlp (restr j V)

variable {ι : Type u} {A B : ι → Over S} (e : ∀ i, A i ⟶ B i)

/-- Restriction along a left anodyne map over `S` is a trivial fibration on maps into a left
fibration. -/
theorem restricts_of_leftAnodyne (j : X ⟶ Y) (hj : leftAnodyne j.left) {V : Over S}
    (hV : leftFibrations V.hom) : Restricts j V := by
  intro P Q a ha
  have : Mono a := ha
  refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j.left a
  have := leftAnodyne_pushoutObjObjι' sq hj _ hV
  let t : sq.pt ⟶ V.left := sq.isPushout.desc u v huv
  have hl : sq.inl ≫ t = u := sq.isPushout.inl_desc _ _ _
  have hr : sq.inr ≫ t = v := sq.isPushout.inr_desc _ _ _
  have c : CommSq t sq.ι V.hom (fst _ _ ≫ Y.hom) := ⟨by
    apply sq.hom_ext
    · rw [reassoc_of% hl, hu, sq.inl_ι_assoc]
      exact (whiskerLeft_fst_assoc _ _ _).symm
    · rw [reassoc_of% hr, hv, sq.inr_ι_assoc]
      exact ((whiskerRight_fst_assoc _ _ _).trans (by rw [Over.w j])).symm⟩
  refine ⟨c.lift, c.fac_right, ?_, ?_⟩
  · exact ((sq.inl_ι_assoc _).symm.trans (congrArg (sq.inl ≫ ·) c.fac_left)).trans hl
  · exact ((sq.inr_ι_assoc _).symm.trans (congrArg (sq.inr ≫ ·) c.fac_left)).trans hr

end InfinityCat.LeftLocalization
