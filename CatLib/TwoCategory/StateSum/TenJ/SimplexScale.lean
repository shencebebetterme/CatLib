/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:27:53 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.TetraScale

/-! # Transporting the outer trace in the 4-simplex calculation

Douglas–Reutter, proof of Lemma 4.1.5. Rebase all ten edges, restrict
the changes to each signed tetrahedron and transport the closed boundary
coupon. The trace of this transported coupon has exactly the five
outer factors. Identifying the transported coupon with the composite
of the five separately transported face vectors is a further pasting
problem.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ.Simplex
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

/-- A simultaneous choice of equivalent representatives on all ten edges. -/
structure Rebase (s : Simplex G) where
  x01 : B
  x12 : B
  x23 : B
  x34 : B
  x02 : B
  x13 : B
  x24 : B
  x03 : B
  x14 : B
  x04 : B
  h01 : Bicategory.Equivalence x01 s.e01
  h12 : Bicategory.Equivalence x12 s.e12
  h23 : Bicategory.Equivalence x23 s.e23
  h34 : Bicategory.Equivalence x34 s.e34
  h02 : Bicategory.Equivalence x02 s.e02
  h13 : Bicategory.Equivalence x13 s.e13
  h24 : Bicategory.Equivalence x24 s.e24
  h03 : Bicategory.Equivalence x03 s.e03
  h14 : Bicategory.Equivalence x14 s.e14
  h04 : Bicategory.Equivalence x04 s.e04

namespace Rebase
variable {s : Simplex G} (d : s.Rebase)

/-- Transport the labels of all triangles. -/
def target : Simplex G where
  e01 := d.x01
  e12 := d.x12
  e23 := d.x23
  e34 := d.x34
  e02 := d.x02
  e13 := d.x13
  e24 := d.x24
  e03 := d.x03
  e14 := d.x14
  e04 := d.x04
  t012 := G.map d.h01.hom d.h12.hom ≫ s.t012 ≫ d.h02.inv
  t013 := G.map d.h01.hom d.h13.hom ≫ s.t013 ≫ d.h03.inv
  t014 := G.map d.h01.hom d.h14.hom ≫ s.t014 ≫ d.h04.inv
  t023 := G.map d.h02.hom d.h23.hom ≫ s.t023 ≫ d.h03.inv
  t024 := G.map d.h02.hom d.h24.hom ≫ s.t024 ≫ d.h04.inv
  t034 := G.map d.h03.hom d.h34.hom ≫ s.t034 ≫ d.h04.inv
  t123 := G.map d.h12.hom d.h23.hom ≫ s.t123 ≫ d.h13.inv
  t124 := G.map d.h12.hom d.h24.hom ≫ s.t124 ≫ d.h14.inv
  t134 := G.map d.h13.hom d.h34.hom ≫ s.t134 ≫ d.h14.inv
  t234 := G.map d.h23.hom d.h34.hom ≫ s.t234 ≫ d.h24.inv

/-- Restrict the edge changes to face `0123`. -/
abbrev q0123 : s.q0123.Rebase :=
  ⟨d.x01, d.x12, d.x23, d.x02, d.x13, d.x03,
    d.h01, d.h12, d.h23, d.h02, d.h13, d.h03⟩

/-- Restrict the edge changes to face `0134`. -/
abbrev q0134 : s.q0134.Rebase :=
  ⟨d.x01, d.x13, d.x34, d.x03, d.x14, d.x04,
    d.h01, d.h13, d.h34, d.h03, d.h14, d.h04⟩

/-- Restrict the edge changes to face `1234`. -/
abbrev q1234 : s.q1234.Rebase :=
  ⟨d.x12, d.x23, d.x34, d.x13, d.x24, d.x14,
    d.h12, d.h23, d.h34, d.h13, d.h24, d.h14⟩

/-- Restrict the edge changes to face `0124`. -/
abbrev q0124 : s.q0124.Rebase :=
  ⟨d.x01, d.x12, d.x24, d.x02, d.x14, d.x04,
    d.h01, d.h12, d.h24, d.h02, d.h14, d.h04⟩

/-- Restrict the edge changes to face `0234`. -/
abbrev q0234 : s.q0234.Rebase :=
  ⟨d.x02, d.x23, d.x34, d.x03, d.x24, d.x04,
    d.h02, d.h23, d.h34, d.h03, d.h24, d.h04⟩

/-- Transport on the input of the pentagon. -/
def inputEquivalence : Bicategory.Equivalence d.target.input s.input :=
  tensorEdges d.q0123.inputEquivalence d.h34 G

/-- Cancel the internal edges of the initial path of the pentagon. -/
def start : d.target.start ≅ d.inputEquivalence.hom ≫ s.start ≫ d.h04.inv := by
  let t : d.q0123.target.left ≫ d.h03.hom ≅ d.q0123.input ≫ s.q0123.left :=
    (d.q0123.left ▷ᵢ d.h03.hom) ≪≫
      Tetra.Rebase.triangle d.q0123.input s.q0123.left d.h03
  change _ ≅ G.map d.q0123.input d.h34.hom ≫ s.start ≫ d.h04.inv
  refine post (Pasting.slot₁ G t d.h34.hom) (s.t034 ≫ d.h04.inv) ?_ ?_
  · simp only [Simplex.start, first, Tetra.left, q0123, Simplex.q0123,
      Simplex.q0234, Tetra.Rebase.target, target, G.R_comp, Category.assoc]
  · simp only [Simplex.start, first, Tetra.left, Simplex.q0123, Simplex.q0234,
      G.R_comp, Category.assoc]

variable (k : Type*) [Field k] [IsAlgClosed k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [FinitePresemisimple k B]

/-- Change the coordinates of a signed face, in the order of Definition 3.3.8. -/
def send (o : Bool) (i : Slot) : (s.face o i).space ≃ₗ[k] (d.target.face o i).space := by
  cases o <;> cases i
  · exact d.q0234.pos k
  · exact d.q0124.pos k
  · exact d.q1234.neg k
  · exact d.q0134.neg k
  · exact d.q0123.neg k
  · exact d.q0123.pos k
  · exact d.q0134.pos k
  · exact d.q1234.pos k
  · exact d.q0124.neg k
  · exact d.q0234.neg k

/-- Change coordinates on endomorphisms of the initial path. -/
def onCoupon : (s.start ⟶ s.start) ≃ₗ[k] (d.target.start ⟶ d.target.start) :=
  edgeHom d.inputEquivalence d.h04 k d.start d.start

variable [SimpleObject G.unit] [SimpleObject s.e01] [SimpleObject s.e12]
    [SimpleObject s.e23] [SimpleObject s.e34] [SimpleObject s.e04]
    {S : Surface G} (c : S.Circular) (lin : TensorLinear k G)

include c in
/-- Closing the transported endomorphism multiplies either signed
10j evaluation by the five outer planar dimensions. -/
theorem trace_coupon (o : Bool) (x : ∀ i, (s.face o i).space) :
    (S.trace k lin d.target.input d.target.e04).tr d.target.start
      (d.onCoupon k (s.coupon o x)) =
    S.planar.rightDim k d.h01.hom * S.planar.rightDim k d.h12.hom *
      S.planar.rightDim k d.h23.hom * S.planar.rightDim k d.h34.hom *
      S.planar.rightDim k d.h04.hom * s.form lin (S.trace k lin _ _) o x := by
  have h := S.transfer_map_scalar k lin (S.transfer_map_scalar k lin
    (S.transfer_map_scalar k lin (S.planar.transfer_rightDim k d.h01.hom)
      (S.planar.transfer_rightDim k d.h12.hom)) (S.planar.transfer_rightDim k d.h23.hom))
      (S.planar.transfer_rightDim k d.h34.hom)
  have e := edgeHom_pair d.inputEquivalence d.h04 k d.start d.start c lin _ h
    (s.coupon o x) (𝟙 s.start)
  have i : d.onCoupon k (𝟙 s.start) = 𝟙 d.target.start := by
    let F := conjugateEdges d.inputEquivalence d.h04
    change Linear.homCongr k d.start.symm d.start.symm (F.map (𝟙 s.start)) = _
    rw [F.map_id, Linear.homCongr_apply]
    exact (congrArg (fun t => t ≫ d.start.inv) (Category.comp_id d.start.hom)).trans d.start.hom_inv_id
  rw [CyclicTrace.contraction_apply, CyclicTrace.contraction_apply, Category.comp_id] at e
  unfold onCoupon at i
  rw [i, Category.comp_id] at e
  rw [s.form_front]
  exact e

end Rebase
end CatLib.TwoCategory.StateSum.TenJ.Simplex
