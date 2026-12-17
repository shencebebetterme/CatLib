/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:46:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-! # Lifting monoidal comparisons over a faithful fiber functor -/

@[expose] public section
namespace CatLib

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

variable (F : C ⥤ E) (G : C ⥤ D) (U : D ⥤ E)
    [F.Monoidal] [U.Monoidal] [U.Faithful] (i : F ≅ G ⋙ U)
    (e : 𝟙_ D ≅ G.obj (𝟙_ C)) (m : ∀ X Y, G.obj X ⊗ G.obj Y ≅ G.obj (X ⊗ Y))
    (he : ε U ≫ U.map e.hom = ε F ≫ i.hom.app (𝟙_ C))
    (hm : ∀ X Y, μ U (G.obj X) (G.obj Y) ≫ U.map (m X Y).hom =
      (i.inv.app X ⊗ₘ i.inv.app Y) ≫ μ F X Y ≫ i.hom.app (X ⊗ Y))

/-- A comparison with a monoidal fiber functor lifts to a monoidal functor
if its unit and tensor maps lift to isomorphisms above the specified maps.
The supplied comparison then gives a monoidal identification of the fibers. -/
@[instance_reducible] noncomputable def monoidalOfFiberIso : G.Monoidal := by
  letI := Functor.Monoidal.transport i
  letI := laxMonoidalOfComposite G U e.hom (fun X Y => (m X Y).hom) he hm
  letI : IsIso (ε G) := e.isIso_hom
  letI (X Y : C) : IsIso (μ G X Y) := (m X Y).isIso_hom
  exact Functor.Monoidal.ofLaxMonoidal G

/-- The original comparison respects the lifted monoidal structure. -/
theorem isMonoidal_monoidalOfFiberIso :
    letI := monoidalOfFiberIso F G U i e m he hm
    i.hom.IsMonoidal := by
  let := monoidalOfFiberIso F G U i e m he hm
  constructor
  · exact he.symm
  · intro X Y
    change μ F X Y ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ U (G.obj X) (G.obj Y) ≫ U.map (m X Y).hom
    rw [hm, ← Category.assoc, tensorHom_comp_tensorHom]
    simp

end CatLib
