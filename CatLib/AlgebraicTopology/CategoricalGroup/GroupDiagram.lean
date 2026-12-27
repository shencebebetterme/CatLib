/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:31:06 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Diagram
public import Mathlib.CategoryTheory.SingleObj

@[expose] public section

/-! # Changing the group labelling a diagram

Transport along a group isomorphism works across universes. This
lets the grading live in the universe of the field while the nerve
of the group lives in the universe of the classifying space.
-/

noncomputable section

namespace CatLib.CategoricalGroup.Pentagon.Diagram
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe v u w b c t r
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A] {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S} {G : Type t} {H : Type r} [Group G] [Group H]

/-- Relabel an entire group diagram, including all triangles and associators. -/
def reindex (e : H ≃* G) (x : D.Diagram (SingleObj G)) : D.Diagram (SingleObj H) :=
  x.comap e.toMonoidHom.toFunctor

@[simp] theorem reindex_symm (e : H ≃* G) (x : D.Diagram (SingleObj G)) :
    (x.reindex e).reindex e.symm = x := by
  have m : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id G :=
    MonoidHom.ext fun a => e.apply_symm_apply a
  change x.comap (e.symm.toMonoidHom.toFunctor ⋙ e.toMonoidHom.toFunctor) = _
  rw [← MonoidHom.comp_toFunctor, m, MonoidHom.id_toFunctor]
  rfl

@[simp] theorem reindex_symm_apply (e : H ≃* G) (x : D.Diagram (SingleObj H)) :
    (x.reindex e.symm).reindex e = x := x.reindex_symm e.symm

/-- The label on the identity arrow is unaffected by relabelling. -/
theorem reindex_identity (e : H ≃* G) (x : D.Diagram (SingleObj G)) :
    (x.reindex e).obj (𝟙 (SingleObj.star H)) = x.obj (𝟙 (SingleObj.star G)) :=
  congrArg x.obj (e.toMonoidHom.toFunctor.map_id _)

end CatLib.CategoricalGroup.Pentagon.Diagram
