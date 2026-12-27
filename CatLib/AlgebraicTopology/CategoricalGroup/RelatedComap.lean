/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:32:37 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Related
public import CatLib.AlgebraicTopology.CategoricalGroup.GroupDiagram

@[expose] public section

/-! # Naturality of the cylinder criterion -/

noncomputable section

namespace CatLib.CategoricalGroup.Pentagon.Diagram
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe v u w b c t r
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A] {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S} {G : Type t} {H : Type r} [Group G] [Group H]

open scoped CategoryTheory.Prod

theorem Related.comap {I : Type*} [Category* I] {J : Type*} [Category* J] (F : I ⥤ J)
    (i : I) {x y : D.Diagram J} (r : Related (F.obj i) x y) :
    Related i (x.comap F) (y.comap F) := by
  obtain ⟨z,rfl,rfl,⟨v⟩⟩ := r
  refine ⟨z.comap (F.prod (𝟭 _)),rfl,rfl,⟨?_⟩⟩
  have h : (F.prod (𝟭 (Fin 2))).map ((Prod.interval I).app i) =
      (Prod.interval J).app (F.obj i) := by
    ext
    · exact F.map_id i
    · apply Subsingleton.elim
  exact eqToIso (congrArg z.obj h) ≪≫ v

theorem related_reindex_iff (e : H ≃* G) {x y : D.Diagram (SingleObj G)} :
    Related (SingleObj.star H) (x.reindex e) (y.reindex e) ↔
      Related (SingleObj.star G) x y := by
  constructor
  · intro h
    have m : Related (SingleObj.star G) ((x.reindex e).reindex e.symm)
        ((y.reindex e).reindex e.symm) :=
      h.comap e.symm.toMonoidHom.toFunctor _
    simpa using m
  · intro h
    exact h.comap e.toMonoidHom.toFunctor _

end CatLib.CategoricalGroup.Pentagon.Diagram
