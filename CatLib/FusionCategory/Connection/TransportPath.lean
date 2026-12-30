/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:51:47 +08:00
-/
module

public import CatLib.FusionCategory.Connection.EdgeChange
public import CatLib.FusionCategory.Connection.Composition

/-! # Sliding a vertical edge through paths of arbitrary length -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category Limits
variable {k I : Type*} [Field k] [Fintype I] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {V : I → C} {X G : C ⥤ C} {R S : I → I → Prop}
    (b : Basis k V) (h : Vertical V X R) (g : Vertical V G S)

variable {T : C ⥤ C}

/-- Transport of a coefficient by one vertical translation. -/
def move (φ : G ⋙ T ≅ T ⋙ G) {x z : I} (v w : I) (f : T.obj (V x) ⟶ V z) :
    T.obj (V v) ⟶ V w :=
  T.map (g.into x v) ≫ φ.hom.app (V x) ≫ G.map f ≫ g.out z w

variable (χ : G ⋙ X ≅ X ⋙ G) (φ : G ⋙ T ≅ T ⋙ G)

theorem move_step [T.Additive] [G.Additive] [T.Linear k]
    {x z : I} (v j w : I) (f : T.obj (X.obj (V x)) ⟶ V z) :
    T.map (h.into v j) ≫ move g (joinIso χ φ) (x := x) v w f =
      ∑ i, cell b h g χ x i v j • move g φ (x := i) j w (T.map (h.into x i) ≫ f) := by
  let p := h.into v j ≫ X.map (g.into x v) ≫ χ.hom.app (V x)
  let q := φ.hom.app (X.obj (V x)) ≫ G.map f ≫ g.out z w
  trans T.map p ≫ q
  · simp only [move,Functor.comp_map,joinIso_hom,p,q,T.map_comp,assoc]
  have decomp : f = ∑ i, T.map (h.out x i) ≫ T.map (h.into x i) ≫ f := by
    conv_lhs => rw [← id_comp f,← T.map_id,← h.resolve,T.map_sum,Preadditive.sum_comp]
    simp only [T.map_comp,assoc]
  dsimp only [q]
  conv_lhs => rw [decomp,G.map_sum,Preadditive.sum_comp,Preadditive.comp_sum,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have n := φ.hom.naturality (h.out x i)
  simp only [Functor.comp_map] at n
  have e : p ≫ G.map (h.out x i) = cell b h g χ x i v j • g.into i j := by
    simpa only [p,assoc] using cell_into b h g χ x i v j
  rw [G.map_comp,assoc (G.map _),← reassoc_of% n,← T.map_comp_assoc,e,T.map_smul,
    Linear.smul_comp]
  rfl

omit [Linear k C] in
theorem move_flat (p : T ⟶ 𝟭 C)
    (flat : ∀ Z, p.app (G.obj Z) = φ.hom.app Z ≫ G.map (p.app Z))
    (x v w : I) :
    move g φ (x := x) (z := x) v w (p.app (V x)) =
      p.app (V v) ≫ g.into x v ≫ g.out x w := by
  have a := p.naturality (g.into x v)
  rw [Functor.id_map] at a
  unfold move
  rw [← assoc (φ.hom.app _),← flat,← assoc,a,assoc]

/-- At the final edge one reads a single projected coefficient. -/
theorem move_last [G.Linear k] {x z : I} (v w : I) (e : S z w) (f : X.obj (V x) ⟶ V z) :
    h.into v w ≫ move g χ (x := x) (z := z) v w f =
      cell b h g χ x z v w • ((b.scale z).symm (h.into x z ≫ f) • 𝟙 (V w)) := by
  have t : h.into v w ≫ X.map (g.into x v) ≫ χ.hom.app (V x) ≫ G.map (h.out x z) ≫
      g.out z w = cell b h g χ x z v w • 𝟙 (V w) := by
    simpa only [assoc,Linear.smul_comp,g.dual z w e] using
      congrArg (· ≫ g.out z w) (cell_into b h g χ x z v w)
  conv_lhs => rw [move,h.project b x z f,G.map_smul,Linear.smul_comp,Linear.comp_smul,
    Linear.comp_smul,Linear.comp_smul,t]
  rw [smul_comm]


end CatLib.Connection
