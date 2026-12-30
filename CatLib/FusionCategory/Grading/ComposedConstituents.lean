/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:39:28 +08:00
-/
module

public import CatLib.FusionCategory.Grading.AmbientConstituents

/-! # Composition on simple constituents

For tensor functors a simple in the image of a composite factors
through a simple of the intermediate category. Thus the image on
tensor subcategories is functorial without a dominance assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k : Type*} [Field k] [IsAlgClosed k] {C D E : Type*}
    [Category* C] [Category* D] [Category* E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]

namespace TensorRelation
variable (R : TensorRelation k C D) (S : TensorRelation k D E)

/-- Composition by way of a simple intermediate label. -/
def comp : TensorRelation k C E where
  occurs i z := ∃ x, R.occurs i x ∧ S.occurs x z
  unit := ⟨_,R.unit,S.unit⟩
  dual := by
    rintro _ _ ⟨x,r,s⟩
    exact ⟨_,R.dual r,S.dual s⟩
  mul := by
    rintro _ _ _ _ _ ⟨x,r,s⟩ ⟨y,r',s'⟩ m
    obtain ⟨w,u,t⟩ := S.mul s s' m
    obtain ⟨i,a,b⟩ := R.mul r r' t
    exact ⟨i,⟨w,a,u⟩,b⟩

theorem surjective_comp (r : ∀ x, ∃ i, R.occurs i x) (s : ∀ z, ∃ x, S.occurs x z)
    (z : SimpleClass E) : ∃ i, (R.comp S).occurs i z := by
  obtain ⟨x,hx⟩ := s z
  obtain ⟨i,hi⟩ := r x
  exact ⟨i,x,hi,hx⟩

theorem image_comp (P : ObjectProperty C) : (R.comp S).image P = S.image (R.image P) := by
  apply le_antisymm
  · intro X h z m
    obtain ⟨i,p,x,r,s⟩ := h z m
    exact ⟨x,(R.image_rep P x).mpr ⟨i,p,r⟩,s⟩
  · intro X h z m
    obtain ⟨x,t,s⟩ := h z m
    obtain ⟨i,p,r⟩ := (R.image_rep P x).mp t
    exact ⟨i,p,x,r,s⟩

theorem ext_occurs {T T' : TensorRelation k C D}
    (h : ∀ i x, T.occurs i x ↔ T'.occurs i x) : T = T' := by
  cases T
  cases T'
  congr
  exact funext fun i => funext fun x => propext (h i x)

end TensorRelation

namespace TensorConstituents
variable (k) (F : C ⥤ D) [F.Additive] [F.Monoidal] (L : D ⥤ E) [L.Additive] [L.Monoidal]

theorem occurs_comp_iff (i : SimpleClass C) (z : SimpleClass E) :
    (ofFunctor k (F ⋙ L)).occurs i z ↔
      ∃ x, (ofFunctor k F).occurs i x ∧ (ofFunctor k L).occurs x z := by
  change (∃ g : z.rep ⟶ L.obj (F.obj i.rep), g ≠ 0) ↔ _
  constructor
  · rintro ⟨g,ng⟩
    obtain ⟨x,s,r⟩ := exists_simple_source k L ng
    exact ⟨x,r,s⟩
  · rintro ⟨x,⟨f,nf⟩,⟨g,ng⟩⟩
    change x.rep ⟶ F.obj i.rep at f
    change z.rep ⟶ L.obj x.rep at g
    obtain ⟨p,hp⟩ := (IsMultifusionCategory.semisimple (k := k) _).simple_map_retract nf
    let : IsSplitMono f := IsSplitMono.mk' ⟨p,hp⟩
    exact ⟨g ≫ L.map f,fun h => ng ((cancel_mono (L.map f)).mp (h.trans zero_comp.symm))⟩

theorem relation_comp :
    (ofFunctor k (F ⋙ L)).toTensorRelation =
      (ofFunctor k F).toTensorRelation.comp (ofFunctor k L).toTensorRelation :=
  TensorRelation.ext_occurs (occurs_comp_iff k F L)

theorem image_comp (P : ObjectProperty C) :
    (ofFunctor k (F ⋙ L)).image P = (ofFunctor k L).image ((ofFunctor k F).image P) := by
  rw [relation_comp,TensorRelation.image_comp]

end TensorConstituents
end CatLib
