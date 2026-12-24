/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:12:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.StructuralPath

/-! # Splitting the inputs in symmetric coherence

The tensor bifunctor of a symmetric monoidal category preserves the
braiding. Consequently one can test equality of paths on two families
of inputs separately and then tensor the families pointwise.
-/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory BraidedCategory Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I : Type*} {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

/-- Interchanging the middle two wires commutes with the two block symmetries.
Only symmetry on the outermost pair is needed to cancel their two crossings. -/
@[reassoc] theorem tensorμ_braiding (X Y U V : C) :
    tensorμ X Y U V ≫ ((β_ X U).hom ⊗ₘ (β_ Y V).hom) =
      (β_ (X ⊗ Y) (U ⊗ V)).hom ≫ tensorμ U V X Y := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding X V, tensorHom_def]

variable (c d g : I → C) (e : ∀ i, c i ≅ d i ⊗ g i)

/-- Separate two families of tensor factors at the leaves into whole words. -/
def Boundary.separate : (a : Boundary I) → a.obj c ≅ a.obj d ⊗ a.obj g
  | .empty => (λ_ (𝟙_ C)).symm
  | .wire i => e i
  | .pair a b => (separate a ⊗ᵢ separate b) ≪≫
    { hom := tensorμ _ _ _ _
      inv := tensorδ _ _ _ _
      hom_inv_id := tensorμ_tensorδ _ _ _ _
      inv_hom_id := tensorδ_tensorμ _ _ _ _ }

namespace StructuralPath
variable {a b : Boundary I}

/-- A structural path acts on a pointwise tensor through the two
separate paths. The symmetry case uses the double crossing identity. -/
@[reassoc] theorem separate_natural (p : StructuralPath I a b) :
    (p.iso c).hom ≫ (b.separate c d g e).hom =
      (a.separate c d g e).hom ≫ ((p.iso d).hom ⊗ₘ (p.iso g).hom) := by
  induction p with
  | refl => simp [iso]
  | assoc x y z =>
    simp only [iso, separate, Iso.trans_hom, tensorIso_hom, obj, Category.assoc,
      ← tensorHom_comp_whiskerLeft_assoc, ← tensorHom_comp_whiskerRight_assoc,
      tensor_associativity, associator_naturality_assoc]
  | left x =>
    simp only [iso, separate, obj, Iso.symm_hom, Iso.trans_hom, tensorIso_hom, Category.assoc]
    rw [tensorHom_def' (λ_ (𝟙_ C)).inv, Category.assoc, ← tensor_left_unitality,
      leftUnitor_naturality]
  | swap x y =>
    simp only [iso, separate, obj, Iso.trans_hom, tensorIso_hom, Category.assoc,
      tensorμ_braiding, braiding_naturality_assoc]
  | symm p ih =>
    simp only [iso, Iso.symm_hom]
    rw [Iso.inv_comp_eq, ← Category.assoc, ih, Category.assoc, tensorHom_comp_tensorHom,
      Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id, Category.comp_id]
  | trans p q ih jh =>
    simp only [iso, Iso.trans_hom, Category.assoc, jh]
    rw [← Category.assoc, ih, Category.assoc, tensorHom_comp_tensorHom]
  | pair p q ih jh =>
    simp only [iso, separate, Iso.trans_hom, tensorIso_hom, Category.assoc,
      tensorHom_comp_tensorHom_assoc, ih, jh, ← tensorμ_natural]

include e in
/-- Equality of the two component diagrams suffices. -/
theorem equal_of_factors (p q : StructuralPath I a b)
    (hd : (p.iso d).hom = (q.iso d).hom) (hg : (p.iso g).hom = (q.iso g).hom) :
    (p.iso c).hom = (q.iso c).hom := by
  apply (cancel_mono (b.separate c d g e).hom).mp
  rw [p.separate_natural c d g e, q.separate_natural c d g e, hd, hg]

end StructuralPath
end CatLib.StringDiagram
