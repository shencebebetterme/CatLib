/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:28:36 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.UniversalMap


/-! # Bijections on generators extend to colimits
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w t s
variable {P : Type v} {E : Type w} {M : Type t}
  [Category.{u} P] [Category.{u} E] [Category.{u} M]
  {J : P ⥤ M} {N : E ⥤ M} {F : P ⥤ E}

namespace Pairing

variable (p : Pairing J N F) (Z : E)

theorem iso {A B : P} (e : A ≅ B) (h : Function.Bijective (p.app A Z)) :
    Function.Bijective (p.app B Z) := by
  constructor
  · intro a b hab
    apply (cancel_epi (F.map e.hom)).mp
    apply h.1
    rw [p.left,p.left,hab]
  · intro g
    obtain ⟨a,ha⟩ := h.2 (J.map e.hom ≫ g)
    refine ⟨F.map e.inv ≫ a,?_⟩
    rw [p.left,ha, ← J.map_comp_assoc,e.inv_hom_id,J.map_id,id_comp]

theorem colimit {K : Type s} [Category* K] {D : K ⥤ P} {c : Cocone D}
    (hJ : IsColimit (J.mapCocone c)) (hF : IsColimit (F.mapCocone c))
    (h : ∀ i, Function.Bijective (p.app (D.obj i) Z)) :
    Function.Bijective (p.app c.pt Z) := by
  constructor
  · intro a b hab
    apply hF.hom_ext
    intro i
    apply (h i).1
    change p.app _ _ (F.map (c.ι.app i) ≫ a) = p.app _ _ (F.map (c.ι.app i) ≫ b)
    rw [p.left,p.left]
    exact congrArg (J.map (c.ι.app i) ≫ ·) hab
  · intro g
    choose s hs using fun i => (h i).2 (J.map (c.ι.app i) ≫ g)
    let d : Cocone (D ⋙ F) :=
      { pt := Z
        ι :=
          { app i := s i
            naturality i j f := by
              refine Eq.trans ?_ (comp_id (s i)).symm
              apply (h i).1
              change p.app _ _ (F.map (D.map f) ≫ s j) = _
              rw [p.left,hs,hs, ← J.map_comp_assoc,c.w] } }
    refine ⟨hF.desc d,hJ.hom_ext fun i => ?_⟩
    change J.map (c.ι.app i) ≫ p.app _ _ (hF.desc d) = _
    rw [← p.left]
    exact (congrArg (p.app _ _) (hF.fac d i)).trans (hs i)

end Pairing

end CatLib.Kelly.Sketch
