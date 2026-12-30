/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:42:43 +08:00
-/
module

public import CatLib.FusionCategory.Connection.EdgeAdjunction
public import CatLib.FusionCategory.Connection.Transport

/-! # Reflection of a connection square across a flat cap -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category
variable {k I : Type*} [Field k] [Fintype I] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {V : I → C} {X G : C ⥤ C} {R S : I → I → Prop}
    (b : Basis k V) (h : Vertical V X R) (g : Vertical V G S)

variable (χ : G ⋙ X ≅ X ⋙ G) (a : X ⊣ X) (flat : FlatCap χ a.counit)

omit [Preadditive C] [Linear k C] in
include flat in
theorem reflect_cap {Y Z : C} (f : Y ⟶ X.obj Z) :
    X.map (G.map f) ≫ χ.hom.app (X.obj Z) ≫ G.map (a.counit.app Z) =
      X.map (G.map f ≫ χ.inv.app Z) ≫ a.counit.app (G.obj Z) := by
  rw [flat,joinIso_hom,X.map_comp,assoc,assoc,
    ← assoc (X.map (χ.inv.app Z)),← X.map_comp,Iso.inv_hom_id_app,X.map_id,id_comp]

include flat in
theorem cell_bend [X.Linear k] [G.Linear k] (x j v z : I) :
    h.bend b a x j * cell b h g χ j x z v =
      h.bend b a v z * cell b g h χ.symm x v j z := by
  apply (b.scale v).injective
  let f := g.into j z ≫ G.map (h.into x j)
  let u := g.out x v
  let w := f ≫ χ.inv.app (V x) ≫ X.map u
  have ew : w = cell b g h χ.symm x v j z • h.into v z := by
    simpa only [w,f,u,assoc,Iso.symm_hom] using cell_into b g h χ.symm x v j z
  trans h.into z v ≫ X.map (g.into j z) ≫ X.map (G.map (h.into x j)) ≫
    χ.hom.app (X.obj (V x)) ≫ G.map (a.counit.app (V x)) ≫ g.out x v
  · have n := χ.hom.naturality (h.into x j)
    simp only [Functor.comp_map] at n
    rw [reassoc_of% n,← assoc (G.map (X.map _)),← G.map_comp,h.turn b,G.map_smul]
    simp only [cell,Linear.smul_comp,Linear.comp_smul]
    rw [← smul_eq_mul,map_smul,LinearEquiv.apply_symm_apply]
  · have n := a.counit.naturality u
    simp only [Functor.comp_map,Functor.id_map] at n
    rw [reassoc_of% (reflect_cap χ a flat (h.into x j)),← n,
      ← X.map_comp_assoc,← X.map_comp_assoc]
    dsimp only [w,f] at ew
    simp only [assoc] at ew ⊢
    rw [ew,X.map_smul,Linear.smul_comp,Linear.comp_smul]
    rw [mul_comm,← smul_eq_mul,map_smul]
    exact congrArg (_ • ·) (b.scale v |>.apply_symm_apply _).symm


end CatLib.Connection
