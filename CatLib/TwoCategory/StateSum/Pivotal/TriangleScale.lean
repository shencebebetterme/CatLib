/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:21:41 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.PivotalEquivalence
public import CatLib.TwoCategory.StateSum.Pivotal.SphereProduct
public import CatLib.TwoCategory.StateSum.Pivotal.TargetAction

/-! # Triangle rescaling under a change of edge labels

Douglas–Reutter, Lemma 4.1.5, the 2-simplex factor. Tensoring an edge
equivalence with a spectator object preserves the scalar right trace of
its identity. This lets us cut the triangle without assuming simplicity
of the tensor product or of the face label.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] {X Y Z : B}

/-- Closing a target action to the right leaves its coupon outside. -/
theorem Ambi.right_targetAction {q : X ⟶ Y} (a : Ambi q) (z : 𝟙 Y ⟶ 𝟙 Y) :
    a.right (targetAction q z) = a.right (𝟙 q) ≫ z := by
  rw [Ambi.right, ← targetAction_comp, targetAction_naturality, targetAction_unit,
    Ambi.right, whiskerLeft_id, Category.id_comp, Category.assoc]

variable (k : Type*) [Field k] [IsAlgClosed k] [∀ U V : B, Abelian (U ⟶ V)]
  [∀ U V : B, Linear k (U ⟶ V)] [LocallyFiniteSemisimple k B]

/-- A simple target makes the right trace of the identity scalar. -/
theorem Planar.transfer_rightDim (P : Planar B) [SimpleObject Y] (q : X ⟶ Y) :
    P.transfer q (𝟙 _) = P.rightDim k q • 𝟙 (𝟙 Y) := by
  let := LocallyFiniteSemisimple.finite (k := k) Y Y
  rw [Planar.transfer, sourceAction_id, Planar.rightDim]
  obtain ⟨r,hr⟩ := endomorphism_simple_eq_smul_id k ((P.dual q).right (𝟙 q))
  rw [← hr, map_smul, scalar_id, smul_eq_mul, mul_one]

omit [IsAlgClosed k] [LocallyFiniteSemisimple k B] in
/-- A linear pseudofunctor preserving planar traces preserves a scalar
right trace, including when the image of the target is nonsimple. -/
theorem Planar.transfer_map_scalar {P : Planar B} {T : B ⥤ᵖ B}
    (s : Preserves P T) [(T.mapFunctor Y Y).Additive] [(T.mapFunctor Y Y).Linear k]
    {q : X ⟶ Y} {r : k} (hq : P.transfer q (𝟙 _) = r • 𝟙 (𝟙 Y)) :
    P.transfer (T.map q) (𝟙 _) = r • 𝟙 (𝟙 (T.obj Y)) := by
  have h := Compatible.transfer_map s q (𝟙 _)
  rw [mapRegion_id, hq, mapRegion_smul, mapRegion_id] at h
  exact h

variable [Strict B] {G : MonoidStructure B} (lin : TensorLinear k G)
variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ : B}

/-- Comparison of the cubical tensor with the composite of its two
one-variable maps, in the order used to transport a triangle. -/
def tensorRouteIso (G : MonoidStructure B) (q₁ : X₁ ⟶ Y₁) (q₂ : X₂ ⟶ Y₂) :
    G.map q₁ q₂ ≅ G.R q₁ X₂ ≫ G.L Y₁ q₂ :=
  eqToIso (show G.map q₁ q₂ = G.map (q₁ ≫ 𝟙 Y₁) (𝟙 X₂ ≫ q₂) by simp) ≪≫
    G.tensor.mapComp (a := (X₁,X₂)) (b := (Y₁,X₂)) (c := (Y₁,Y₂))
      (q₁,𝟙 X₂) (𝟙 Y₁,q₂)

section
include lin
omit [IsAlgClosed k]

/-- Scalar transfers multiply under the two successive whiskerings,
with no simplicity assumption on any of the four objects. -/
theorem Surface.transfer_tensor_scalar (S : Surface G) {q₁ : X₁ ⟶ Y₁} {q₂ : X₂ ⟶ Y₂}
    {r₁ r₂ : k} (h₁ : S.planar.transfer q₁ (𝟙 _) = r₁ • 𝟙 (𝟙 Y₁))
    (h₂ : S.planar.transfer q₂ (𝟙 _) = r₂ • 𝟙 (𝟙 Y₂)) :
    S.planar.transfer (G.R q₁ X₂ ≫ G.L Y₁ q₂) (𝟙 _) =
      (r₁ * r₂) • 𝟙 (𝟙 (G.obj Y₁ Y₂)) := by
  let := lin.left_add
  let := lin.left_linear
  let := lin.right_add
  let := lin.right_linear
  erw [S.compatible.transfer_comp, Planar.transfer_map_scalar k (S.right X₂) h₁,
    S.planar.transfer_smul, Planar.transfer_map_scalar k (S.left Y₁) h₂, mul_smul]
  rfl

/-- The same rule for the tensor 1-cell itself. -/
theorem Surface.transfer_map_scalar (S : Surface G) {q₁ : X₁ ⟶ Y₁} {q₂ : X₂ ⟶ Y₂}
    {r₁ r₂ : k} (h₁ : S.planar.transfer q₁ (𝟙 _) = r₁ • 𝟙 (𝟙 Y₁))
    (h₂ : S.planar.transfer q₂ (𝟙 _) = r₂ • 𝟙 (𝟙 Y₂)) :
    S.planar.transfer (G.map q₁ q₂) (𝟙 _) = (r₁ * r₂) • 𝟙 (𝟙 (G.obj Y₁ Y₂)) :=
  (S.planar.transfer_iso (tensorRouteIso G q₁ q₂) _).trans (S.transfer_tensor_scalar k lin h₁ h₂)

end

variable [SimpleObject Y₁] [SimpleObject Y₂] [SimpleObject Y₃]

include lin in
/-- The two incoming edges contribute their planar factors independently. -/
theorem Surface.transfer_tensor_id (S : Surface G) (q₁ : X₁ ⟶ Y₁) (q₂ : X₂ ⟶ Y₂) :
    S.planar.transfer (G.R q₁ X₂ ≫ G.L Y₁ q₂) (𝟙 _) =
      (S.planar.rightDim k q₁ * S.planar.rightDim k q₂) • 𝟙 (𝟙 (G.obj Y₁ Y₂)) :=
  S.transfer_tensor_scalar k lin (S.planar.transfer_rightDim k q₁) (S.planar.transfer_rightDim k q₂)

namespace Surface.Circular
variable {S : Surface G} (c : S.Circular) [SimpleObject G.unit]

include c

/-- Cutting along a strand whose closed right trace is a scalar identity
multiplies a whiskered coupon evaluation by that scalar. -/
theorem trace_whiskerLeft_scalar (q : X ⟶ Y) (r : k)
    (hq : S.planar.transfer q (𝟙 _) = r • 𝟙 (𝟙 Y)) {f : Y ⟶ Z} (u : f ⟶ f) :
    (S.trace k lin X Z).tr (q ≫ f) (q ◁ u) = r * (S.trace k lin Y Z).tr f u := by
  rw [Planar.transfer, sourceAction_id] at hq
  have h := c.front_cut k lin (targetAction q ((S.planar.dual f).left u))
  rw [Ambi.right_targetAction, hq, Linear.smul_comp, Category.id_comp, map_smul,
    smul_eq_mul] at h
  rw [S.evaluate_left, (S.compatible.comp q f).left, Ambi.comp_left, S.evaluate_left k lin u]
  exact h

/-- The inverse of the third edge equivalence contributes the right
planar dimension of the forward equivalence. -/
theorem trace_whiskerRight_inv [SimpleObject Y] (e : Bicategory.Equivalence X Y)
    {f : Z ⟶ Y} (u : f ⟶ f) :
    (S.trace k lin Z X).tr (f ≫ e.inv) (u ▷ e.inv) =
      S.planar.rightDim k e.hom * (S.trace k lin Z Y).tr f u := by
  have h : (S.planar.trace k Y X).tr e.inv (𝟙 e.inv) = S.planar.rightDim k e.hom := by
    apply mul_right_cancel₀ (show S.dim k lin (𝟙 Y) ≠ 0 from S.F_ne_zero k lin Y)
    exact (S.evaluate_simple k lin (𝟙 e.inv)).symm.trans
      ((c.dim_inv k lin e).trans (c.dim_rightDim k lin e.hom))
  rw [← horizontal_id, S.horizontal_trace, h]

variable (e₁ : Bicategory.Equivalence X₁ Y₁) (e₂ : Bicategory.Equivalence X₂ Y₂)
    (e₃ : Bicategory.Equivalence X₃ Y₃)

/-- The trace of a triangle coupon rescales by the product of the three
right planar dimensions of the edge equivalences. -/
theorem trace_triangle_scale {f : G.obj Y₁ Y₂ ⟶ Y₃} (u : f ⟶ f) :
    (S.trace k lin (G.obj X₁ X₂) X₃).tr
      ((G.R e₁.hom X₂ ≫ G.L Y₁ e₂.hom) ≫ f ≫ e₃.inv)
      ((G.R e₁.hom X₂ ≫ G.L Y₁ e₂.hom) ◁ (u ▷ e₃.inv)) =
    S.planar.rightDim k e₁.hom * S.planar.rightDim k e₂.hom * S.planar.rightDim k e₃.hom *
      (S.trace k lin (G.obj Y₁ Y₂) Y₃).tr f u := by
  rw [c.trace_whiskerLeft_scalar k lin _ _ (S.transfer_tensor_id k lin e₁.hom e₂.hom),
    c.trace_whiskerRight_inv k lin, ← mul_assoc]

/-- The 2-simplex factor in the proof of DR Lemma 4.1.5. -/
theorem dim_triangle_scale (f : G.obj Y₁ Y₂ ⟶ Y₃) :
    S.dim k lin ((G.R e₁.hom X₂ ≫ G.L Y₁ e₂.hom) ≫ f ≫ e₃.inv) =
      S.planar.rightDim k e₁.hom * S.planar.rightDim k e₂.hom * S.planar.rightDim k e₃.hom *
        S.dim k lin f := by
  simpa only [Surface.dim, id_whiskerRight, whiskerLeft_id] using
    c.trace_triangle_scale k lin e₁ e₂ e₃ (𝟙 f)

/-- The same formula for a face label identified with the transported
label by a 2-isomorphism. Here the tensor is the original cubical tensor
and the outgoing edge uses the chosen planar adjoint, as in DR. -/
theorem dim_triangle_scale_iso {f : G.obj Y₁ Y₂ ⟶ Y₃} {g : G.obj X₁ X₂ ⟶ X₃}
    (i : g ≅ G.map e₁.hom e₂.hom ≫ f ≫ (S.planar.dual e₃.hom).star) :
    S.dim k lin g =
      S.planar.rightDim k e₁.hom * S.planar.rightDim k e₂.hom * S.planar.rightDim k e₃.hom *
        S.dim k lin f := by
  let j := tensorRouteIso G e₁.hom e₂.hom
  let p := (rightAdjointIso e₃.adj (S.planar.dual e₃.hom).out).symm
  refine (S.dim_iso k lin (i ≪≫ (G.map e₁.hom e₂.hom ◁ᵢ (f ◁ᵢ p)) ≪≫
    j ▷ᵢ (f ≫ e₃.inv))).trans ?_
  exact c.dim_triangle_scale k lin e₁ e₂ e₃ f

end Surface.Circular
end CatLib.TwoCategory.StateSum
