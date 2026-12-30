/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:06:33 +08:00
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Monoidal mates

A monoidal comparison between strong monoidal left adjoints induces
a monoidal comparison between their lax monoidal right adjoints.
-/

public section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] {R S : D ⥤ C} [R.LaxMonoidal] [S.LaxMonoidal]
    (a : F ⊣ R) (b : G ⊣ S) [a.IsMonoidal] [b.IsMonoidal]

/-- Monoidality passes to the right mate of a natural transformation. -/
theorem conjugateEquiv_monoidal (u : G ⟶ F) [NatTrans.IsMonoidal u] :
    NatTrans.IsMonoidal (conjugateEquiv a b u) := by
  have h : conjugateEquiv a b u =
      R.rightUnitor.inv ≫ Functor.whiskerLeft R b.unit ≫
        (Functor.associator R G S).inv ≫
          Functor.whiskerRight (Functor.whiskerLeft R u ≫ a.counit) S ≫ S.leftUnitor.hom := by
    ext X
    simp
  rw [h]
  infer_instance

/-- The isomorphism of right adjoints induced by a monoidal isomorphism
of left adjoints is itself monoidal. -/
theorem conjugateIsoEquiv_monoidal (u : G ≅ F) [NatTrans.IsMonoidal u.hom] :
    NatTrans.IsMonoidal (conjugateIsoEquiv a b u).hom :=
  conjugateEquiv_monoidal a b u.hom

section Factorization

variable {B Z : Type*} [Category* B] [Category* Z] [MonoidalCategory B] [MonoidalCategory Z]
  {L : C ⥤ B} {U : B ⥤ C} (d : L ⊣ U)
  (e : B ≌ D) (i : Z ≌ B) (u : L ⋙ e.functor ≅ F)

/-- If a left adjoint factors through an equivalence, its right adjoint
factors through the inverse. The second equivalence allows a replacement
of the intermediate category by an equivalent model. -/
noncomputable def rightMateFactor :
    R ≅ (e.inverse ⋙ i.inverse) ⋙ i.functor ⋙ U :=
  conjugateIsoEquiv a (d.comp e.toAdjunction) u ≪≫
    Functor.isoWhiskerLeft e.inverse (U.leftUnitor.symm ≪≫
      Functor.isoWhiskerRight i.counitIso.symm U ≪≫
      Functor.associator i.inverse i.functor U) ≪≫
    (Functor.associator e.inverse i.inverse (i.functor ⋙ U)).symm

variable [L.Monoidal] [U.LaxMonoidal] [d.IsMonoidal] [e.functor.Monoidal] [i.functor.Monoidal]
   [e.inverse.Monoidal] [i.inverse.Monoidal] [e.IsMonoidal] [i.IsMonoidal]

theorem rightMateFactor_monoidal [NatTrans.IsMonoidal u.hom] :
    NatTrans.IsMonoidal (rightMateFactor a d e i u).hom := by
  have h := conjugateIsoEquiv_monoidal a (d.comp e.toAdjunction) u
  have : NatTrans.IsMonoidal i.counitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal i.counit)
  simp only [rightMateFactor, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  infer_instance

end Factorization
end CatLib
