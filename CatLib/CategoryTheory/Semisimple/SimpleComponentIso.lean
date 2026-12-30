/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:37:40 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.LinearTransformations
public import CatLib.CategoryTheory.Semisimple.CompatibleIso

/-! # Natural isomorphisms from their simple components -/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
  (k : Type*) [Field k] [Linear k C] [Linear k D]
  (split : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X)
  (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]

/-- On a split semisimple source, a family F(Sᵢ) ≅ G(Sᵢ) extends to a natural isomorphism F ≅ G. -/
def isoOfSimpleComponents (v : ∀ i : SimpleClass C, F.obj i.rep ≅ G.obj i.rep) : F ≅ G :=
  isoOfCompatibleComponents ss F G v
    (natural_on_split_simples k split F G (fun j => (v j).hom))

@[simp] theorem isoOfSimpleComponents_hom_app (v : ∀ i : SimpleClass C, F.obj i.rep ≅ G.obj i.rep)
    (i : SimpleClass C) : (isoOfSimpleComponents k split ss F G v).hom.app i.rep = (v i).hom :=
  isoOfCompatibleComponents_hom_app ss F G v
    (natural_on_split_simples k split F G (fun j => (v j).hom)) i

end CatLib.Semisimple
