/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:31:50 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TensorProjector
public import CatLib.FusionCategory.Grading.FiberParts

/-! # Convolution of homogeneous summands

For a fixed product degree, the elementary tensor summands need
not have disjoint simple supports. Their splittings are nevertheless
orthogonal in the tensor product. This identifies the actual summand
and computes its Frobenius–Perron dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits Semisimple
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G) [Fintype γ.support]

local notation "ss" => IsMultifusionCategory.semisimple (C := C) k
local notation "P" => γ.homogeneousPart

theorem degreeProjector_tensor_support (g : G) (X Y : C) :
    (γ.degreeProjector g).app (X ⊗ Y) = ∑ a : γ.support,
      (γ.degreeProjector a.val).app X ⊗ₘ (γ.degreeProjector (a.val⁻¹ * g)).app Y :=
  γ.degreeProjector_tensor (⟨Subtype.val,Subtype.val_injective⟩ : γ.support ↪ G)
    (fun i => ⟨γ.onSupport.degree i,rfl⟩) g X Y

/-- The biproduct over all pairs of degrees with ordered product `g`
is the universal homogeneous subobject of the tensor product. -/
def tensorPart (g : G) (X Y : C) : SupportedPart (γ.component k C g) (X ⊗ Y) := by
  let V (a : γ.support) := (P a.val X).obj ⊗ (P (a.val⁻¹ * g) Y).obj
  let u (a : γ.support) : V a ⟶ X ⊗ Y :=
    (P a.val X).ι ⊗ₘ (P (a.val⁻¹ * g) Y).ι
  let v (a : γ.support) : X ⊗ Y ⟶ V a :=
    (P a.val X).retraction (ss) ⊗ₘ (P (a.val⁻¹ * g) Y).retraction (ss)
  have eq (a : γ.support) : v a ≫ u a =
      (γ.degreeProjector a.val).app X ⊗ₘ (γ.degreeProjector (a.val⁻¹ * g)).app Y := by
    dsimp only [u,v]
    rw [tensorHom_comp_tensorHom,SupportedPart.retraction_ι,SupportedPart.retraction_ι]
    rfl
  refine SupportedPart.ofOrthogonal (ss) (T := {i | γ.degree i = g}) V u v ?_ ?_ ?_
  · intro a
    dsimp only [u,v,V]
    rw [tensorHom_comp_tensorHom,SupportedPart.ι_retraction,SupportedPart.ι_retraction,
      id_tensorHom_id]
  · intro a b ne
    rw [eq,eq,tensorHom_comp_tensorHom]
    have orth : (γ.degreeProjector a.val).app X ≫ (γ.degreeProjector b.val).app X = 0 :=
      supportProjector_disjoint (ss)
        (γ.blocks_disjoint (⟨Subtype.val,Subtype.val_injective⟩ : γ.support ↪ G) ne) X
    rw [orth]
    simp
  · simp_rw [eq]
    exact (γ.degreeProjector_tensor_support g X Y).symm

/-- Degree-wise tensor product decomposition, without a commutativity
hypothesis on the grading group. -/
def homogeneousPartTensorIso (g : G) (X Y : C) :
    (P g (X ⊗ Y)).obj ≅
      ⨁ fun a : γ.support => (P a.val X).obj ⊗ (P (a.val⁻¹ * g) Y).obj :=
  (P g (X ⊗ Y)).congr (γ.tensorPart g X Y) (Iso.refl _)

@[reassoc (attr := simp)]
theorem homogeneousPartTensorIso_hom_ι (g : G) (X Y : C) :
    (γ.homogeneousPartTensorIso g X Y).hom ≫
      biproduct.desc (fun a : γ.support => (P a.val X).ι ⊗ₘ (P (a.val⁻¹ * g) Y).ι) =
        (P g (X ⊗ Y)).ι :=
  ((P g (X ⊗ Y)).congr_hom_ι (γ.tensorPart g X Y) (Iso.refl _)).trans (Category.comp_id _)

/-- Naturality in both tensor factors. On the right the map acts
separately on each pair of summands. -/
theorem homogeneousPartTensorIso_naturality (g : G) {X Y X' Y' : C}
    (f : X ⟶ X') (h : Y ⟶ Y') :
    (SupportedPart.projection (P g)).map (f ⊗ₘ h) ≫
        (γ.homogeneousPartTensorIso g X' Y').hom =
      (γ.homogeneousPartTensorIso g X Y).hom ≫ biproduct.map (fun a : γ.support =>
        (SupportedPart.projection (P a.val)).map f ⊗ₘ
          (SupportedPart.projection (P (a.val⁻¹ * g))).map h) := by
  let j (U V : C) := biproduct.desc (fun a : γ.support =>
    (P a.val U).ι ⊗ₘ (P (a.val⁻¹ * g) V).ι)
  let m (a : γ.support) := (SupportedPart.projection (P a.val)).map f ⊗ₘ
    (SupportedPart.projection (P (a.val⁻¹ * g))).map h
  have inter : biproduct.map m ≫ j X' Y' = j X Y ≫ (f ⊗ₘ h) := by
    apply biproduct.hom_ext'
    intro a
    dsimp only [m,j]
    rw [biproduct.ι_map_assoc,biproduct.ι_desc,biproduct.ι_desc_assoc,
      tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      SupportedPart.projection_map_ι,SupportedPart.projection_map_ι]
  have : Mono (j X' Y') := (γ.tensorPart g X' Y').mono
  change _ = (γ.homogeneousPartTensorIso g X Y).hom ≫ biproduct.map m
  apply (cancel_mono (j X' Y')).mp
  rw [Category.assoc,Category.assoc]
  refine Eq.trans ?_ (congrArg ((γ.homogeneousPartTensorIso g X Y).hom ≫ ·) inter.symm)
  rw [← Category.assoc _ (j X Y)]
  dsimp only [j]
  rw [homogeneousPartTensorIso_hom_ι, homogeneousPartTensorIso_hom_ι,
    SupportedPart.projection_map_ι]

theorem homogeneousPart_fpDim_tensor (g : G) (X Y : C) :
    fusionFPDim k (P g (X ⊗ Y)).obj =
      ∑ a : γ.support, fusionFPDim k (P a.val X).obj *
        fusionFPDim k (P (a.val⁻¹ * g) Y).obj := by
  rw [fusionFPDim_iso k (γ.homogeneousPartTensorIso g X Y),fusionFPDim_biproduct]
  exact Finset.sum_congr rfl fun _ _ => fusionFPDim_tensor k _ _

end CatLib.FusionGrading
