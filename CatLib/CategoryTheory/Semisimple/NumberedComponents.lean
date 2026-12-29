/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:59:03 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso

/-! # Prescribing the components of an isomorphism on a numbered simple family -/

@[expose] public section
namespace CatLib.Semisimple
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- The chosen objects can be any representatives. In particular this
allows the actual tensor unit and simple tensor products. -/
theorem exists_iso_of_numbering {C D I : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (k : Type*) [Field k] [Linear k C] [Linear k D]
    (split : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X)
    (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (e : I ≃ SimpleClass C) (V : I → C) (r : ∀ i, (e i).rep ≅ V i)
    (v : ∀ i, F.obj (V i) ≅ G.obj (V i)) :
    ∃ α : F ≅ G, ∀ i, α.app (V i) = v i := by
  let w := Equiv.piCongrLeft (fun x : SimpleClass C => F.obj x.rep ≅ G.obj x.rep) e
    (fun i => F.mapIso (r i) ≪≫ v i ≪≫ (G.mapIso (r i)).symm)
  let α := isoOfSimpleComponents k split ss F G w
  have app (i : I) : α.hom.app (e i).rep =
      (F.mapIso (r i) ≪≫ v i ≪≫ (G.mapIso (r i)).symm).hom := by
    rw [show α.hom.app (e i).rep = _ from isoOfSimpleComponents_hom_app k split ss F G w _]
    exact congrArg Iso.hom (Equiv.piCongrLeft_apply_apply _ e _ i)
  refine ⟨α,fun i => Iso.ext ?_⟩
  apply (cancel_epi (F.map (r i).hom)).mp
  change F.map (r i).hom ≫ α.hom.app _ = _
  rw [α.hom.naturality,app]
  simp

end CatLib.Semisimple
