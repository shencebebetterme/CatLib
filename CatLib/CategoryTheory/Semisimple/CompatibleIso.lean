/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:43:50 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FiniteNaturalMaps

/-! # Natural isomorphisms from compatible simple components

For additive functors with preadditive target a family of isomorphisms
on simple representatives extends uniquely as soon as it commutes with
the division algebras of simple endomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
  (ss : ∀ X : C, IsFiniteSemisimple X)
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  (v : ∀ i : SimpleClass C, F.obj i.rep ≅ G.obj i.rep)
  (h : ∀ (i j : SimpleClass C) (f : i.rep ⟶ j.rep), F.map f ≫ (v j).hom = (v i).hom ≫ G.map f)

/-- The natural isomorphism determined by compatible simple components. -/
def isoOfCompatibleComponents : F ≅ G :=
  CategoryTheory.Semisimple.IsRetractOfFiniteSum.extendIso F G
    (fun X => (ss X).isRetractOfFiniteSum) v h

@[simp] theorem isoOfCompatibleComponents_hom_app (i : SimpleClass C) :
    (isoOfCompatibleComponents ss F G v h).hom.app i.rep = (v i).hom :=
  extend_rep F G ss (fun j => (v j).hom) h i

include ss in
/-- A family of component isomorphisms extends uniquely if and only if each
component intertwines the two actions of its simple endomorphism algebra. -/
theorem existsUnique_iso_iff :
    (∃! e : F ≅ G, ∀ i : SimpleClass C, e.hom.app i.rep = (v i).hom) ↔
      ∀ (i : SimpleClass C) (f : i.rep ⟶ i.rep),
        F.map f ≫ (v i).hom = (v i).hom ≫ G.map f := by
  constructor
  · rintro ⟨e, he, _⟩ i f
    rw [← he i, e.hom.naturality]
  intro q
  let h := natural_on_simples_of_endomorphisms F G (fun i => (v i).hom) q
  refine ⟨isoOfCompatibleComponents ss F G v h,
    isoOfCompatibleComponents_hom_app ss F G v h, fun e he => ?_⟩
  apply Iso.ext
  apply additive_natTrans_ext ss F G
  intro i
  rw [he, isoOfCompatibleComponents_hom_app]

end CatLib.Semisimple
