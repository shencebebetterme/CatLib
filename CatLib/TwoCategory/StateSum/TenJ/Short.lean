/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:17:20 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.ExchangeMate
public import CatLib.TwoCategory.StateSum.TenJ.ShortGeometry
public import CatLib.TwoCategory.StateSum.TenJ.ShortSquare

/-! # The short side of the pentagon

Douglas–Reutter, Lemma 4.3.7, invertibility of `SC₊`. Fix all
boundary data except the shared triangle `024`. After changing the
parentheses, the two faces form a square whose mate is another
interchanger. Thus the composition along this path is an isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ.Simplex
open CategoryTheory Bicategory Gray
open scoped Classical TensorProduct _root_.DirectSum
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    (s : Simplex G) (k : Type*) [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- The shared triangle ranges over one representative of each simple class. -/
abbrev ShortLabel := SimpleClass (G.obj s.e02 s.e24 ⟶ s.e04)

/-- Face vectors in traversal order, summed over the shared triangle. -/
abbrev ShortDomain := ⨁ i : s.ShortLabel,
  (s.with024 i.rep).q0234.Pos ⊗[k] (s.with024 i.rep).q0124.Pos

/-- Reassociate the label-dependent first face of each summand. -/
def shortFaces : s.ShortDomain k ≃ₗ[k]
    ShortChannels k (G.L s.e02 s.t234) (G.R s.t012 s.e24) s.shortX s.q0124.right :=
  DirectSum.congrLinearEquiv fun i : s.ShortLabel =>
    TensorProduct.congr ((s.with024 i.rep).shortFace k) (LinearEquiv.refl k _)

variable [IsAlgClosed k] [LocallyFiniteSemisimple k B] [Fintype s.ShortLabel] (P : Planar B)

/-- The positive shortside pentagon composite is a linear equivalence.
The adjunctions are used to construct the inverse. -/
def shortSide : s.ShortDomain k ≃ₗ[k] (s.start ⟶ s.fourth) :=
  (s.shortFaces k).trans <|
    (shortEquiv
      ((leftTensor G (G.obj s.e01 s.e12)).mapAdjunction (P.dual s.t234).out)
      ((leftTensor G s.e02).mapAdjunction (P.dual s.t234).out)
      (P.dual (G.R s.t012 s.e24)).back k s.shortX s.q0124.right
      (G.interchanger s.t012 (P.dual s.t234).star).symm).trans (s.shortSpace k).symm

/-- Evaluation is exactly the composite of the two original arcs,
including the interchange in the second arc. -/
theorem shortSide_single (i : s.ShortLabel) (u : (s.with024 i.rep).q0234.Pos)
    (v : (s.with024 i.rep).q0124.Pos) :
    s.shortSide k P (DirectSum.lof k _ _ i (u ⊗ₜ[k] v)) =
      (s.with024 i.rep).a0234.map u ≫ (s.with024 i.rep).a0124.map v := by
  simp only [shortSide, shortFaces, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  apply (s.shortSpace k).symm_apply_eq.mpr
  exact (shortEquiv_single _ _ _ _ _ _ _ _ (G.mate_interchanger s.t012 (P.dual s.t234).out)
    i _ v).trans ((s.with024 i.rep).shortSpace_map k u v).symm

end CatLib.TwoCategory.StateSum.TenJ.Simplex
