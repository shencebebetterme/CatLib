/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:33:37 +08:00
-/
module

public import CatLib.Models.GradedVec.TensorLineVectors
public import CatLib.FusionCategory.Center.IdentityAutBasic

/-! # Characters of a grading group act by tensor automorphisms

Each multiplicative character scales the homogeneous component of degree
`g` by its value at `g`. Homogeneous lines detect the character. No
finiteness hypothesis on the group is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec

open CategoryTheory MonoidalCategory

set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G]
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

/-- Scalar action of a character in each degree. -/
def characterMap (χ : G →* kˣ) (V : GradedVec k G) : V ⟶ V :=
  ObjectProperty.homMk (Discrete.natTrans fun g => (χ g.as : k) • 𝟙 _)

@[simp] theorem characterMap_apply (χ : G →* kˣ) (V : GradedVec k G) (g : G)
    (x : V.obj.obj ⟨g⟩) : (characterMap χ V).hom.app ⟨g⟩ x = (χ g : k) • x := rfl

theorem characterMap_of_support (χ : G →* kˣ) (V : GradedVec k G)
    (h : ∀ g ∈ support k G V.obj, χ g = 1) : characterMap χ V = 𝟙 V := by
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply NatTrans.ext
  funext ⟨g⟩
  apply ModuleCat.hom_ext
  ext x
  change (χ g : k) • x = x
  rcases subsingleton_or_nontrivial (V.obj.obj ⟨g⟩) with hz|hn
  · exact Subsingleton.elim _ _
  · simp [h g hn]

theorem characterMap_tensor (χ : G →* kˣ) (V W : GradedVec k G) :
    characterMap χ (V ⊗ W) = characterMap χ V ⊗ₘ characterMap χ W := by
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply homogeneousTensor_ext V.obj W.obj
  intro a b x y
  change (χ (a*b) : k) • pureTensor V.obj W.obj rfl x y =
    ((characterMap χ V).hom ⊗ₘ (characterMap χ W).hom).app ⟨a*b⟩ _
  simp only [tensorHom_pureTensor, characterMap_apply, pureTensor_smul_left, pureTensor_smul_right,
    smul_smul, map_mul, Units.val_mul]
  rw [mul_comm]

/-- The invertible scalar action on one graded space. -/
def characterIso (χ : G →* kˣ) (V : GradedVec k G) : V ≅ V where
  hom := characterMap χ V
  inv := characterMap χ⁻¹ V
  hom_inv_id := by
    apply ObjectProperty.hom_ext (IsFinite k G)
    apply NatTrans.ext
    funext ⟨g⟩
    apply ModuleCat.hom_ext
    ext x
    change (χ⁻¹ g : k) • (χ g : k) • x = x
    simp [smul_smul]
  inv_hom_id := by
    apply ObjectProperty.hom_ext (IsFinite k G)
    apply NatTrans.ext
    funext ⟨g⟩
    apply ModuleCat.hom_ext
    ext x
    change (χ g : k) • (χ⁻¹ g : k) • x = x
    simp [smul_smul]

/-- The monoidal automorphism of the identity associated to a character. -/
def characterAut (χ : G →* kˣ) : TensorIdentityAut (GradedVec k G) := by
  let e : 𝟭 (GradedVec k G) ≅ 𝟭 _ := NatIso.ofComponents (characterIso χ) (by
    intro V W f
    apply ObjectProperty.hom_ext (IsFinite k G)
    apply NatTrans.ext
    funext ⟨g⟩
    change f.hom.app ⟨g⟩ ≫ ((χ g : k) • 𝟙 _) = ((χ g : k) • 𝟙 _) ≫ f.hom.app ⟨g⟩
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id])
  refine ⟨Aut.of e, show e.hom.IsMonoidal from ?_⟩
  constructor
  · change 𝟙 _ ≫ characterMap χ (𝟙_ _) = 𝟙 _
    rw [Category.id_comp]
    apply characterMap_of_support
    intro g hg
    by_cases h : g = 1
    · simp [h]
    · exact False.elim (not_nontrivial_iff_subsingleton.mpr
        (ModuleCat.isZero_iff_subsingleton.mp (convolutionUnit_isZero k G g h)) hg)
  · intro V W
    change 𝟙 _ ≫ characterMap χ (V ⊗ W) = (characterMap χ V ⊗ₘ characterMap χ W) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, characterMap_tensor]

@[simp] theorem characterAut_app (χ : G →* kˣ) (V : GradedVec k G) :
    (characterAut χ).app V = characterMap χ V := rfl

/-- A homogeneous line detects the character in its degree. -/
theorem characterAut_line_ne (χ : G →* kˣ) (g : G) (h : χ g ≠ 1) :
    (characterAut χ).app (line k g) ≠ 𝟙 _ := by
  intro e
  have he := congrArg (fun f : line k g ⟶ line k g =>
    (lineSelf k g).hom (f.hom.app ⟨g⟩ (lineVector g))) e
  change (lineSelf k g).hom ((χ g : k) • (lineSelf k g).inv (1 : k)) =
    (lineSelf k g).hom ((lineSelf k g).inv (1 : k)) at he
  apply h
  apply Units.ext
  simpa using he

end CatLib.GradedVec
