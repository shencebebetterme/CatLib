import CatLib.TQFT.LinkOrientation

/-! # Reversing just one label, and changing the ribbon target -/

noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open CatLib CatLib.TQFT LinkDiagram

variable {C D : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [Category* D] [MonoidalCategory D] [BraidedCategory D] [RigidCategory D]
    (r : RibbonStructure C) (s : RibbonStructure D)
    (V : Bool → C)

example (L : LinkDiagram Bool) :
    reorient id (reorient id L) = L := reorient_twice _ _

example :
    value (fun a : Bool => if a then (V a)ᘁ else V a) r
        (reorient id (hopf (.of (.up true)) (.of (.up false)))) =
      r.positiveHopf (V true) (V false) :=
  (value_reorient V r id _).trans (value_hopf V r _ _)

example (H : C ⥤ D) [H.Braided] (h : ∀ X, H.map (r.θ.hom.app X) = s.θ.hom.app (H.obj X))
    (L : LinkDiagram Bool) :
    ε H ≫ H.map (value V r L).asHom = (value (H.obj ∘ V) s L).asHom ≫ ε H :=
  value_natural r s H h V _ (fun _ => Iso.refl _) L

#print axioms value_natural
#print axioms value_iso
#print axioms value_substitute
#print axioms substitute_id
#print axioms substitute_substitute
#print axioms reorient_twice
#print axioms value_reorient
