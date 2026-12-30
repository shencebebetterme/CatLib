/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 10:09:29 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Dominance
public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects

/-! # Simple constituents under dominant additive functors

The source decomposition argument applies to any finite semisimple
object. In a semisimple target, dominance puts each simple in the
image of a single simple.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- A nonzero map into a tensor image has nonzero projection to the
image of at least one simple constituent. -/
theorem IsFiniteSemisimple.exists_simple_source {X : C} (ss : IsFiniteSemisimple X)
    (F : C ⥤ D) [F.Additive] {Y : D} {f : Y ⟶ F.obj X} (hf : f ≠ 0) :
    ∃ l : SimpleClass C, (∃ g : Y ⟶ F.obj l.rep, g ≠ 0) ∧ ∃ p : l.rep ⟶ X, p ≠ 0 := by
  obtain ⟨n,v,⟨e⟩⟩ := ss.exists_rep_decomposition
  let q := F.mapIso e ≪≫ F.mapBiproduct (fun j => (v j).rep)
  have ex : ∃ j, f ≫ q.hom ≫ biproduct.π _ j ≠ 0 := by
    by_contra! h
    apply hf
    apply (cancel_mono q.hom).mp
    apply biproduct.hom_ext
    intro j
    simpa using h j
  obtain ⟨j,nz⟩ := ex
  refine ⟨v j, ⟨_,nz⟩, biproduct.ι (fun i => (v i).rep) j ≫ e.inv, ?_⟩
  intro z
  have h := congrArg (· ≫ e.hom ≫ biproduct.π (fun i => (v i).rep) j) z
  exact id_nonzero _ (by simpa using h)

/-- A simple in the target occurs under the image of a source simple. -/
theorem IsDominant.exists_simple_map_of_semisimple
    (src : ∀ X : C, IsFiniteSemisimple X) (tgt : ∀ X : D, IsFiniteSemisimple X)
    (F : C ⥤ D) [F.Additive] (dom : IsDominant F)
    (Y : D) [Simple Y] : ∃ (i : SimpleClass C) (f : Y ⟶ F.obj i.rep), f ≠ 0 := by
  obtain ⟨X,m,hm⟩ := (isDominant_iff_simples F tgt).mp dom Y inferInstance
  have nm : m ≠ 0 := fun z => Simple.not_isZero Y (IsZero.of_mono_eq_zero _ z)
  obtain ⟨i,u,_⟩ := (src X).exists_simple_source F nm
  exact ⟨i,u⟩

/-- Dominance and semisimplicity place each simple in the image of a
single simple summand of a source object. -/
theorem IsDominant.exists_simple_retract_of_semisimple
    (src : ∀ X : C, IsFiniteSemisimple X) (tgt : ∀ X : D, IsFiniteSemisimple X)
    (F : C ⥤ D) [F.Additive] (dom : IsDominant F)
    (Y : D) [Simple Y] : ∃ i : SimpleClass C, Nonempty (Retract Y (F.obj i.rep)) := by
  obtain ⟨i,f,hf⟩ := IsDominant.exists_simple_map_of_semisimple src tgt F dom Y
  obtain ⟨g,hg⟩ := (tgt _).simple_map_retract hf
  exact ⟨i,⟨⟨f,g,hg⟩⟩⟩

end CatLib
