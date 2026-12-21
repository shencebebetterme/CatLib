/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:27:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Projection

/-! # The two triangles of the split cross quotient -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
open CategoryTheory.Adjunction
variable {T P : Monad C} {f : T ⟶ P} {g : P ⟶ T} (h : f ≫ g = 𝟙 T)
    {L : T.Algebra ⥤ P.Algebra} (a : L ⊣ Monad.algebraFunctorOfMonadHom f)
local notation "R" => Monad.algebraFunctorOfMonadHom f
local notation "W" => Monad.algebraFunctorOfMonadHom g
local notation "BA" => T.adj.comp a.toMonad.adj
local notation "J" => Monad.comparison (BA)
local notation "K" => Monad.comparison a

theorem productQuotient_action (M : P.Algebra) :
    (productQuotient f a).hom.app M.A ≫ M.a = ((J).obj ((K).obj M)).a := by
  let i : P.forget ≅ (K) ⋙ a.toMonad.forget ⋙ T.forget := Iso.refl _
  have z := transform_action P.adj (BA) (K) i M
  change transform P.adj (BA) (K) i M.A ≫ P.forget.map (P.adj.counit.app M) ≫ 𝟙 _ =
    (a.toMonad.forget ⋙ T.forget).map
      ((T.free ⋙ a.toMonad.free).map (𝟙 _) ≫ (BA).counit.app ((K).obj M)) at z
  erw [comp_id,CategoryTheory.Functor.map_id,id_comp,Monad.adj_counit P] at z
  change (transform P.adj (BA) (K) i M.A ≫ 𝟙 _) ≫ M.a = _
  rw [comp_id]
  exact z

theorem recover (j : T ⟶ P) (X : C) :
    T.map (P.η.app X) ≫ j.app (P.obj X) ≫ P.μ.app X = j.app X := by
  erw [j.naturality_assoc,P.right_unit,comp_id]
  rfl

theorem inclusion_quotient : inclusion T a.toMonad ≫ (productQuotient f a).hom = f := by
  have e (M : P.Algebra) :
      (inclusion T a.toMonad ≫ (productQuotient f a).hom).app M.A ≫ M.a =
      f.app M.A ≫ M.a := by
    change ((inclusion T a.toMonad).app M.A ≫ (productQuotient f a).hom.app M.A) ≫ M.a = _
    rw [assoc,productQuotient_action]
    exact restrict_action T a.toMonad ((K).obj M)
  ext X
  apply (recover _ X).symm.trans
  exact (congrArg (T.map (P.η.app X) ≫ ·) (e (P.free.obj X))).trans (recover f X)

include h in
theorem section_free (X : C) :
    T.free.map (T.η.app X) ≫ T.adj.counit.app ((R).obj ((W).obj (T.free.obj X))) =
      (sectionIso h).hom.app (T.free.obj X) := by
  apply Monad.Algebra.Hom.ext
  erw [Monad.adj_counit T]
  change T.map (T.η.app X) ≫ f.app (T.obj X) ≫ g.app (T.obj X) ≫ T.μ.app X = 𝟙 _
  rw [← assoc (f.app _),retract_app h,id_comp,T.right_unit]

variable [MonoidalCategory C] [IsBimonad T] [IsBimonad P]
    (t : IsBimonadHom f) (s : IsBimonadHom g)

theorem quotient_projection :
    letI := quotientBimonad a t
    (productQuotient f a).hom ≫ g = projection (augmentation a t s h) := by
  let := quotientBimonad a t
  ext X
  erw [projection_app,augmentation_action]
  let M := (W).obj (T.free.obj X)
  have e := productQuotient_action a M
  change _ = (a.toMonad.forget ⋙ T.forget).map ((BA).counit.app ((K).obj M)) at e
  erw [comp_counit_app,Monad.adj_counit a.toMonad] at e
  apply (recover ((productQuotient f a).hom ≫ g) X).symm.trans
  change (product T a.toMonad).map (T.η.app X) ≫
    ((productQuotient f a).hom.app M.A ≫ g.app M.A) ≫ T.μ.app X = _
  rw [assoc]
  change (product T a.toMonad).map (T.η.app X) ≫
    (productQuotient f a).hom.app M.A ≫ M.a = _
  rw [e]
  change ((L.map (T.free.map (T.η.app X)) ≫
    L.map (T.adj.counit.app ((R).obj M)) ≫ a.counit.app M)).f = _
  erw [← assoc,← L.map_comp,section_free h]

end CatLib.Bimonad.Cross
