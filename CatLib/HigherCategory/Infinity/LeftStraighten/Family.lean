/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.AlgebraicTopology.Quasicategory.LeftFibration.Basic
public import Mathlib.AlgebraicTopology.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

@[expose] public section
/-! # Families over a simplicial set -/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace InfinityCat.LeftStraighten

/-- A family over the simplicial set `B`: a type for each simplex of `B`, on which the simplicial
operators act functorially. -/
structure Family (B : SSet.{u}) : Type (u + 1) where
  /-- The members of the family over a simplex. -/
  Fibre {d : SimplexCategoryᵒᵖ} : B.obj d → Type u
  /-- An operator that takes the simplex `b` to `b'` takes members over `b` to members over `b'`. -/
  act {d d' : SimplexCategoryᵒᵖ} {b : B.obj d} {b' : B.obj d'} (θ : d ⟶ d') :
    B.map θ b = b' → Fibre b → Fibre b'
  act_id {d : SimplexCategoryᵒᵖ} {b : B.obj d} (h : B.map (𝟙 d) b = b) (v : Fibre b) :
    act (𝟙 d) h v = v
  act_act {d d' d'' : SimplexCategoryᵒᵖ} {b : B.obj d} {b' : B.obj d'} {b'' : B.obj d''}
    (θ : d ⟶ d') (h : B.map θ b = b') (θ' : d' ⟶ d'') (h' : B.map θ' b' = b'') (v : Fibre b) :
    act θ' h' (act θ h v) = act (θ ≫ θ') (by rw [Functor.map_comp_apply, h, h']) v

namespace Family

variable {B B' B'' : SSet.{u}} (e : Family B)

/-- The total simplicial set of a family. -/
def total : SSet.{u} where
  obj d := Σ b : B.obj d, e.Fibre b
  map θ := ↾fun p => ⟨B.map θ p.1, e.act θ rfl p.2⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨b, v⟩ := p
    change (⟨B.map (𝟙 d) b, e.act (𝟙 d) rfl v⟩ : Σ b : B.obj d, e.Fibre b) = ⟨b, v⟩
    have key : ∀ (b' : B.obj d) (h : B.map (𝟙 d) b = b'),
        (⟨B.map (𝟙 d) b, e.act (𝟙 d) rfl v⟩ : Σ b : B.obj d, e.Fibre b) =
          ⟨b', e.act (𝟙 d) h v⟩ := by
      rintro _ rfl; rfl
    rw [key b (Functor.map_id_apply B d b), act_id]
  map_comp {d d' d''} θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨b, v⟩ := p
    change (⟨B.map (θ ≫ θ') b, e.act (θ ≫ θ') rfl v⟩ : Σ b : B.obj d'', e.Fibre b) =
      ⟨B.map θ' (B.map θ b), e.act θ' rfl (e.act θ rfl v)⟩
    have key : ∀ (b' : B.obj d'') (h : B.map (θ ≫ θ') b = b'),
        (⟨B.map (θ ≫ θ') b, e.act (θ ≫ θ') rfl v⟩ : Σ b : B.obj d'', e.Fibre b) =
          ⟨b', e.act (θ ≫ θ') h v⟩ := by
      rintro _ rfl; rfl
    rw [key _ (Functor.map_comp_apply B θ θ' b), act_act]

/-- The projection of the total simplicial set of a family. -/
def proj : e.total ⟶ B where
  app _ := ↾fun p => p.1
  naturality _ _ _ := rfl

end Family

end InfinityCat.LeftStraighten
