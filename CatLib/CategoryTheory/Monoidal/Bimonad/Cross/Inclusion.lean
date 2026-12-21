/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:11:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Strict
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.MonadMap

/-! # The unit morphism to a cross product -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
open CategoryTheory.Adjunction
variable (T : Monad C) (Q : Monad T.Algebra)
local notation "J" => Monad.comparison (T.adj.comp Q.adj)

def inclusion : T ⟶ product T Q :=
  (adjToMonadIso T).inv ≫ monadMap (T.adj.comp Q.adj) T.adj Q.forget (Iso.refl _)

theorem inclusion_app (X : C) :
    (inclusion T Q).app X = (Q.η.app (T.free.obj X)).f := by
  have h : mate (T.adj.comp Q.adj) T.adj Q.forget (Iso.refl _) X = Q.η.app (T.free.obj X) := by
    apply (T.adj.homEquiv _ _).injective
    erw [mate,Equiv.apply_symm_apply,Iso.refl_hom,NatTrans.id_app,comp_id,
      comp_unit_app]
    change T.adj.unit.app X ≫ T.forget.map (Q.adj.unit.app _) =
      T.adj.unit.app X ≫ T.forget.map (Q.η.app _)
    rw [Monad.adj_unit Q]
  change 𝟙 _ ≫ T.forget.map (mate (T.adj.comp Q.adj) T.adj Q.forget (Iso.refl _) X) ≫ 𝟙 _ = _
  erw [h,id_comp,comp_id]
  rfl

theorem restrict_action (M : Q.Algebra) :
    (inclusion T Q).app M.A.A ≫ ((J).obj M).a = M.A.a := by
  change (inclusion T Q).app M.A.A ≫ (Q.forget ⋙ T.forget).map
    ((T.adj.comp Q.adj).counit.app M) = _
  rw [inclusion_app,comp_counit_app]
  change ((Q.η.app (T.free.obj M.A.A)) ≫ Q.map (T.adj.counit.app M.A) ≫
    Q.forget.map (Q.adj.counit.app M)).f = M.A.a
  erw [← Q.unit_naturality_assoc T.Algebra,Monad.adj_counit Q]
  change (T.adj.counit.app M.A ≫ Q.η.app M.A ≫ M.a).f = M.A.a
  erw [M.unit,comp_id,Monad.adj_counit T]

def restrictIso : Q.forget ≅ (J) ⋙ Monad.algebraFunctorOfMonadHom (inclusion T Q) :=
  NatIso.ofComponents (fun M => Monad.Algebra.isoMk (A := M.A)
    (B := (Monad.algebraFunctorOfMonadHom (inclusion T Q)).obj ((J).obj M))
    (Iso.refl _) (by
      change T.map (𝟙 M.A.A) ≫ (inclusion T Q).app M.A.A ≫ ((J).obj M).a = M.A.a ≫ 𝟙 _
      rw [T.map_id,id_comp,comp_id,restrict_action])) (by
        intro M N g
        exact Monad.Algebra.Hom.ext ((comp_id g.f.f).trans (id_comp g.f.f).symm))

theorem product_pairs [(J).IsEquivalence] : HasPairs (inclusion T Q) :=
  (criteria _).2.mp ((Functor.isRightAdjoint_comp_iff_right (J) _).mp
    (Functor.isRightAdjoint_of_iso (restrictIso T Q)))

end CatLib.Bimonad.Cross
