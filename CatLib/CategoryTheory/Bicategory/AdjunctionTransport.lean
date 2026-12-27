/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Adjoints
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Transport and reflection of adjunctions

Transport either adjoint across an isomorphism. To lift an adjunction
through a pseudofunctor, fullness on endomorphisms lifts the two
structure maps and faithfulness reflects the triangles. Thus a local
equivalence reflects existence of both adjoints, without hypotheses
on the other objects of the bicategories.
-/

@[expose] public section
noncomputable section
universe w v u w₁ w₂ v₁ v₂ u₁ u₂
open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {c d : B}

section Transport

variable {f f' : c ⟶ d} {g : d ⟶ c}

/-- An adjunction `f ⊣ g` carried along an isomorphism `e : f ≅ f'` of its left adjoint: the unit
is followed by `e`, the counit is preceded by the inverse of `e`. -/
def Adjunction.ofIsoLeft (adj : f ⊣ g) (e : f ≅ f') : f' ⊣ g where
  unit := adj.unit ≫ e.hom ▷ g
  counit := g ◁ e.inv ≫ adj.counit
  left_triangle := by
    calc
      _ = 𝟙 _ ⊗≫ adj.unit ▷ f' ⊗≫ (e.hom ▷ (g ≫ f') ≫ f' ◁ g ◁ e.inv) ⊗≫
            f' ◁ adj.counit ⊗≫ 𝟙 _ := by
        dsimp only [leftZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ f' ≫ (f ≫ g) ◁ e.inv) ⊗≫
            (e.hom ▷ (g ≫ f) ≫ f' ◁ adj.counit) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
      _ = 𝟙 _ ⊗≫ 𝟙 c ◁ e.inv ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ e.hom ▷ 𝟙 d ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]
        dsimp only [leftZigzag]
        bicategory
      _ = (λ_ f').hom ≫ (e.inv ≫ e.hom) ≫ (ρ_ f').inv := by
        rw [adj.left_triangle]
        bicategory
      _ = _ := by
        rw [Iso.inv_hom_id, Category.id_comp]
  right_triangle := by
    calc
      _ = 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ g ◁ (e.hom ≫ e.inv) ▷ g ⊗≫ adj.counit ▷ g ⊗≫ 𝟙 _ := by
        dsimp only [rightZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        dsimp only [rightZigzag]
        bicategory
      _ = _ := by
        rw [adj.right_triangle]
        bicategory

end Transport

/-- An adjunction transports along an isomorphism of the right adjoint. -/
def Adjunction.ofIsoRight {f : c ⟶ d} {g g' : d ⟶ c} (adj : f ⊣ g) (i : g ≅ g') : f ⊣ g' where
  unit := adj.unit ≫ f ◁ i.hom
  counit := i.inv ▷ f ≫ adj.counit
  left_triangle := by
    calc leftZigzag (adj.unit ≫ f ◁ i.hom) (i.inv ▷ f ≫ adj.counit)
        = adj.unit ▷ f ⊗≫ f ◁ (i.hom ≫ i.inv) ▷ f ⊗≫ f ◁ adj.counit := by
          rw [leftZigzag]; bicategory
      _ = leftZigzag adj.unit adj.counit := by rw [i.hom_inv_id, leftZigzag]; bicategory
      _ = _ := adj.left_triangle
  right_triangle := by
    calc rightZigzag (adj.unit ≫ f ◁ i.hom) (i.inv ▷ f ≫ adj.counit)
        = g' ◁ adj.unit ⊗≫ (g' ◁ f ◁ i.hom ≫ i.inv ▷ (f ≫ g')) ⊗≫ adj.counit ▷ g' := by
          rw [rightZigzag]; bicategory
      _ = (g' ◁ adj.unit ≫ i.inv ▷ (f ≫ g)) ⊗≫ ((g ≫ f) ◁ i.hom ≫ adj.counit ▷ g') := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ i.inv ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange, rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
      _ = _ := by rw [i.inv_hom_id]; bicategory

/-- An isomorphic 1-cell admits both adjoints. -/
theorem HasBothAdjoints.of_iso {f g : c ⟶ d} (e : f ≅ g) (h : HasBothAdjoints f) :
    HasBothAdjoints g := by
  obtain ⟨⟨⟨_, a⟩⟩, ⟨⟨_, b⟩⟩⟩ := h
  exact .ofAdjunctions (a.ofIsoLeft e) (b.ofIsoRight e)

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C) {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The image of a left zigzag of any two 2-morphisms. -/
theorem map₂_leftZigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag ((F.mapId a).inv ≫ F.map₂ η ≫ (F.mapComp f g).hom)
      ((F.mapComp g f).inv ≫ F.map₂ ε ≫ (F.mapId b).hom) =
    (F.mapId a).inv ▷ F.map f ⊗≫ (F.mapComp (𝟙 a) f).inv ≫
      F.map₂ (leftZigzag η ε) ≫
        (F.mapComp f (𝟙 b)).hom ⊗≫ F.map f ◁ (F.mapId b).hom := by
  simp [leftZigzag, bicategoricalComp]

/-- The image of a right zigzag of any two 2-morphisms. -/
theorem map₂_rightZigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag ((F.mapId a).inv ≫ F.map₂ η ≫ (F.mapComp f g).hom)
      ((F.mapComp g f).inv ≫ F.map₂ ε ≫ (F.mapId b).hom) =
    F.map g ◁ (F.mapId a).inv ⊗≫ (F.mapComp g (𝟙 a)).inv ≫
      F.map₂ (rightZigzag η ε) ≫
        (F.mapComp (𝟙 b) g).hom ⊗≫ (F.mapId b).hom ▷ F.map g := by
  simp [rightZigzag, bicategoricalComp, F.map₂_iso_inv]

/-- **Adjunctions are reflected.**  If a pseudofunctor is full and faithful on the categories of
1-morphisms among `a` and `b`, then `f ⊣ g` as soon as their images are adjoint; the unit of the
adjunction is over the given one. -/
theorem exists_adjunction_of_map [(F.mapFunctor a a).Full] [(F.mapFunctor b b).Full]
    [(F.mapFunctor a b).Faithful] [(F.mapFunctor b a).Faithful]
    (adj : F.map f ⊣ F.map g) :
    ∃ adj' : f ⊣ g, F.map₂ adj'.unit = (F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv ∧
      F.map₂ adj'.counit = (F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv := by
  obtain ⟨η, hη⟩ := (F.mapFunctor a a).map_surjective
    ((F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv : F.map (𝟙 a) ⟶ F.map (f ≫ g))
  obtain ⟨ε, hε⟩ := (F.mapFunctor b b).map_surjective
    ((F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv : F.map (g ≫ f) ⟶ F.map (𝟙 b))
  replace hη : F.map₂ η = (F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv := hη
  replace hε : F.map₂ ε = (F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv := hε
  have hη' : (F.mapId a).inv ≫ F.map₂ η ≫ (F.mapComp f g).hom = adj.unit := by simp [hη]
  have hε' : (F.mapComp g f).inv ≫ F.map₂ ε ≫ (F.mapId b).hom = adj.counit := by simp [hε]
  refine ⟨⟨η, ε, (F.mapFunctor a b).map_injective ?_, (F.mapFunctor b a).map_injective ?_⟩,
    hη, hε⟩
  · show F.map₂ (leftZigzag η ε) = F.map₂ _
    have h := map₂_leftZigzag F η ε
    rw [hη', hε', adj.left_triangle] at h
    rw [← cancel_epi ((F.mapId a).inv ▷ F.map f ≫ (F.mapComp (𝟙 a) f).inv),
      ← cancel_mono ((F.mapComp f (𝟙 b)).hom ≫ F.map f ◁ (F.mapId b).hom)]
    simp only [bicategoricalComp, Category.assoc] at h ⊢
    simpa [F.map₂_iso_inv] using h.symm
  · show F.map₂ (rightZigzag η ε) = F.map₂ _
    have h := map₂_rightZigzag F η ε
    rw [hη', hε', adj.right_triangle] at h
    rw [← cancel_epi (F.map g ◁ (F.mapId a).inv ≫ (F.mapComp g (𝟙 a)).inv),
      ← cancel_mono ((F.mapComp (𝟙 b) g).hom ≫ (F.mapId b).hom ▷ F.map g)]
    simp only [bicategoricalComp, Category.assoc] at h ⊢
    simpa [F.map₂_iso_inv] using h.symm

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Bicategory

/-- A pseudofunctor inducing equivalences on hom categories reflects both adjoints. -/
theorem HasBothAdjoints.of_map {B C : Type*} [Bicategory B] [Bicategory C] (F : B ⥤ᵖ C)
    (hF : ∀ x y, (F.mapFunctor x y).IsEquivalence) {x y : B} {f : x ⟶ y}
    (h : HasBothAdjoints (F.map f)) : HasBothAdjoints f := by
  obtain ⟨⟨⟨r, a⟩⟩, ⟨⟨l, b⟩⟩⟩ := h
  let G := F.mapFunctor y x
  have := hF y x
  have := hF x y
  have := hF x x
  have := hF y y
  obtain ⟨a', -⟩ := F.exists_adjunction_of_map (f := f) (g := G.objPreimage r)
    (a.ofIsoRight (G.objObjPreimageIso r).symm)
  obtain ⟨b', -⟩ := F.exists_adjunction_of_map (f := G.objPreimage l) (g := f)
    (b.ofIsoLeft (G.objObjPreimageIso l).symm)
  exact .ofAdjunctions a' b'

end CategoryTheory.Bicategory
