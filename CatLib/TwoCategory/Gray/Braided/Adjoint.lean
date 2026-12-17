/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:57:31 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Symmetry

/-! # The symmetry axiom and the adjoint triangle

For a syllepsis, equality of the two reductions of the triple crossing
is exactly the adjoint triangle on the original contraction and its
transposed inverse. In particular the two given contraction cells supply
an adjoint equivalence without changing either one.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

omit [Strict B] in
/-- Sliding the two contractions past each other is equivalent to the
triangle identity with unit `p.symm` and counit `q`. -/
theorem triple_iff_triangle {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X}
    (p : f ≫ g ≅ 𝟙 X) (q : g ≫ f ≅ 𝟙 Y) :
    whiskerRightIso p f ≪≫ λ_ f = α_ _ _ _ ≪≫ whiskerLeftIso f q ≪≫ ρ_ f ↔
      leftZigzagIso p.symm q = λ_ f ≪≫ (ρ_ f).symm := by
  let u := whiskerRightIso p f
  let v := whiskerLeftIso f q
  have k : leftZigzagIso p.symm q = u.symm ≪≫ α_ f g f ≪≫ v := by
    apply Iso.ext
    dsimp [leftZigzagIso, bicategoricalIsoComp, u, v]
    simp
  rw [k]
  change u ≪≫ λ_ f = α_ f g f ≪≫ v ≪≫ ρ_ f ↔ _
  simp only [Iso.ext_iff, Iso.trans_hom, Iso.symm_hom]
  conv_rhs =>
    rw [← cancel_epi u.hom, ← cancel_mono (ρ_ f).hom]
    simp
  exact eq_comm

namespace Symmetry
variable {b : Braiding G} (s : Symmetry b)

/-- The adjoint equivalence with exactly the two specified contraction cells. -/
def component (X Y : B) : Bicategory.Equivalence (G.obj X Y) (G.obj Y X) where
  hom := b.braid.atPair X Y
  inv := b.braid.atPair Y X
  unit := (s.contraction.cell X Y).symm
  counit := s.contraction.cell Y X
  left_triangle := (triple_iff_triangle _ _).mp (s.triple X Y)

@[simp] theorem component_counit (X Y : B) :
    (s.component X Y).counit = s.contraction.cell Y X := rfl

/-- A syllepsis is symmetric if the transposed braidings with these same
unit and counit cells satisfy the adjoint triangles. -/
def ofTriangle (t : Syllepsis b)
    (h : ∀ X Y : B, leftZigzagIso (t.contraction.cell X Y).symm (t.contraction.cell Y X) =
      λ_ (b.braid.atPair X Y) ≪≫ (ρ_ _).symm) : Symmetry b where
  toSyllepsis := t
  triple X Y := (triple_iff_triangle _ _).mpr (h X Y)

end Symmetry
end CatLib.TwoCategory.Gray
