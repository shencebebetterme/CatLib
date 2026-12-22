/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:15:25 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Reindex

/-! # Inverting the grading with the ordinary tensor flip -/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.Reverse
open CategoryTheory MonoidalCategory
universe u
variable {k G : Type u} [Field k] [Group G]
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "D" => Discrete G ⥤ ModuleCat k
local notation "w" => (fun _ _ _ : G => (1 : kˣ))
local notation "R" => reindexDiagram (Equiv.inv G)
set_option backward.isDefEq.respectTransparency false


variable (X Y : Discrete G ⥤ ModuleCat k)

def tensor : R Y ⊗ R X ⟶ R (X ⊗ Y) :=
  Discrete.natTrans fun ⟨g⟩ => convolutionDesc (R Y) (R X) fun a b h =>
    (β_ (Y.obj ⟨a⁻¹⟩) (X.obj ⟨b⁻¹⟩)).hom ≫
      convolutionι X Y b⁻¹ a⁻¹ g⁻¹ ((mul_inv_rev a b).symm.trans (congrArg Inv.inv h))

theorem tensor_apply {a b g : G} (p : a*b=g) (y : (R Y).obj ⟨a⟩) (x : (R X).obj ⟨b⟩) :
    (tensor X Y).app ⟨g⟩ (pureTensor (R Y) (R X) p y x) =
      pureTensor X Y ((mul_inv_rev a b).symm.trans (congrArg Inv.inv p)) x y := by
  change convolutionDesc (R Y) (R X) _ _ = _
  rw [desc_pure]
  rfl

def back : R (X ⊗ Y) ⟶ R Y ⊗ R X :=
  Discrete.natTrans fun ⟨g⟩ =>
    let P (a b : G) := (a*b=g⁻¹) → (X.obj ⟨a⟩ ⊗ Y.obj ⟨b⟩ ⟶ (R Y ⊗ R X).obj ⟨g⟩)
    convolutionDesc X Y ((Equiv.piCongrLeft (fun a => ∀ b, P a b) (Equiv.inv G)) fun a =>
      (Equiv.piCongrLeft (P a⁻¹) (Equiv.inv G)) fun b h =>
        (β_ (X.obj ⟨a⁻¹⟩) (Y.obj ⟨b⁻¹⟩)).hom ≫
          convolutionι (R Y) (R X) b a g (inv_injective ((mul_inv_rev b a).trans h)))

theorem back_apply {a b g : G} (p : a⁻¹*b⁻¹=g⁻¹) (x : X.obj ⟨a⁻¹⟩) (y : Y.obj ⟨b⁻¹⟩) :
    (back X Y).app ⟨g⟩ (pureTensor X Y p x y) =
      pureTensor (R Y) (R X) (inv_injective ((mul_inv_rev b a).trans p)) y x := by
  change convolutionDesc X Y _ _ = _
  rw [desc_pure]
  erw [Equiv.piCongrLeft_apply_apply _ (Equiv.inv G) _ a, Equiv.piCongrLeft_apply_apply _ (Equiv.inv G) _ b]
  rfl

def swap : R Y ⊗ R X ≅ R (X ⊗ Y) where
  hom := tensor X Y
  inv := back X Y
  hom_inv_id := by
    apply homogeneousTensor_ext
    intro a b y x
    rw [NatTrans.comp_app,ModuleCat.comp_apply,tensor_apply,back_apply]
    rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext ⟨g⟩
    apply ModuleCat.hom_ext
    ext v
    induction v using convolution_induction X Y g⁻¹ with
    | zero => simp
    | add _ _ hx hy => simp_all
    | pure a b p x y =>
      obtain ⟨a,rfl⟩ := inv_surjective a
      obtain ⟨b,rfl⟩ := inv_surjective b
      rw [NatTrans.comp_app,ModuleCat.comp_apply,back_apply,tensor_apply]
      rfl

def unit : 𝟙_ (D) ≅ R (𝟙_ (D)) :=
  Discrete.natIso fun ⟨g⟩ => by
    classical
    by_cases hg : g = 1
    · exact unitFiberIso hg ≪≫ (unitFiberIso (by rw [hg, inv_one] : g⁻¹ = 1)).symm
    · exact (convolutionUnit_isZero k G g hg).iso
        (convolutionUnit_isZero k G g⁻¹ (by simpa using hg))

theorem unit_vector :
    (unit (k := k) (G := G)).hom.app ⟨1⟩ (unitVector rfl) = unitVector inv_one := by
  classical
  change ((unit (k := k) (G := G)).app ⟨1⟩).hom _ = _
  rw [unit, Discrete.natIso_app]
  simp [unitVector]

end CatLib.GradedVec.Reverse
