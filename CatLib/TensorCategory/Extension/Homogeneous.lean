/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:06:25 +08:00
-/
module

public import CatLib.TensorCategory.Extension.FourthObstruction
public import CatLib.FusionCategory.GradedComponents
public import CatLib.FusionCategory.Dimension.Epimorphism
public import CatLib.CategoryTheory.Abelian.SimpleComponents

/-! # Associator twists on the homogeneous objects of a fusion category

A faithfully graded fusion category supplies a concrete graded reassociation.
The original pentagons commute, and scalar twists by `j(g,h,l)` are coherent
exactly for three-cocycles. Each copy of the zero object retains its label.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
namespace CatLib.FusionGrading
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G]
  (γ : FusionGrading k C G)

/-- A homogeneous object paired with its degree. -/
structure Tagged where
  degree : G
  obj : C
  member : γ.component k C degree obj

/-- The full category of tagged homogeneous objects. -/
abbrev Homogeneous := InducedCategory C (Tagged.obj (γ := γ))

/-- Tensoring homogeneous objects multiplies their degrees. -/
def homogeneousTensor (X Y : γ.Homogeneous) : γ.Homogeneous :=
  ⟨X.degree * Y.degree, X.obj ⊗ Y.obj, γ.tensor_support X.member Y.member⟩

/-- The tensor bifunctor and natural reassociation inherited from the ambient category. -/
def homogeneousReassociation : TensorReassociation γ.Homogeneous where
  tensor := γ.homogeneousTensor
  map f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  map_id X Y := by
    apply InducedCategory.hom_ext
    change 𝟙 X.obj ⊗ₘ 𝟙 Y.obj = 𝟙 (X.obj ⊗ Y.obj)
    simp
  map_comp f g p q := InducedCategory.hom_ext (tensorHom_comp_tensorHom f.hom g.hom p.hom q.hom)
  α X Y Z := InducedCategory.homMk (α_ X.obj Y.obj Z.obj).hom
  naturality f g h := InducedCategory.hom_ext (associator_naturality f.hom g.hom h.hom)

/-- Distinct components are orthogonal in the original category. -/
theorem hom_eq_zero_of_ne {g h : G} {X Y : C} (hx : γ.component k C g X)
    (hy : γ.component k C h Y) (ne : g ≠ h) (f : X ⟶ Y) : f = 0 := by
  apply FusionCenter.hom_ext_from_simple k
  intro i a
  rw [comp_zero]
  by_contra hn
  have ha : a ≠ 0 := fun q => hn (by rw [q,zero_comp])
  exact ne ((hx i ⟨a,ha⟩).symm.trans (hy i ⟨_,hn⟩))

/-- The homogeneous tensor product has the required linearity and
nonvanishing. Faithfulness supplies a nonzero object of each degree. -/
def homogeneousGrading (hf : γ.IsFaithful) : γ.homogeneousReassociation.GradedStructure k G where
  grade X := X.degree
  grade_tensor _ _ := rfl
  orthogonal {X Y} f h :=
    InducedCategory.hom_ext (γ.hom_eq_zero_of_ne X.member Y.member h f.hom)
  nonempty g := by
    obtain ⟨i,hi⟩ := hf g
    exact ⟨⟨g, i.rep, (γ.component_simple_rep _ _).mpr hi⟩, rfl,
      fun q => by
        have h := congrArg (fun f => f.hom) q
        exact id_nonzero i.rep h⟩
  tensor_nonzero {X Y} hx hy := by
    have pos (W : γ.Homogeneous) (hw : 𝟙 W ≠ 0) : 0 < fusionFPDim k W.obj :=
      fusionFPDim_pos_of_nonzero k _ fun z => hw (InducedCategory.hom_ext (z.eq_of_src _ _))
    have h := mul_pos (pos X hx) (pos Y hy)
    rw [← fusionFPDim_tensor] at h
    intro eq
    have e := congrArg (fun f => f.hom) eq
    exact h.ne' (fusionFPDim_of_isZero k ((IsZero.iff_id_eq_zero _).mpr e))
  iso X Y Z := by
    let e : γ.homogeneousTensor (γ.homogeneousTensor X Y) Z ≅
        γ.homogeneousTensor X (γ.homogeneousTensor Y Z) :=
      InducedCategory.isoMk (α_ X.obj Y.obj Z.obj)
    exact e.isIso_hom
  map_smul r f g := by
    apply InducedCategory.hom_ext
    change (r • f.hom) ⊗ₘ g.hom = r • (f.hom ⊗ₘ g.hom)
    simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
  map_smul' r f g := by
    apply InducedCategory.hom_ext
    change f.hom ⊗ₘ (r • g.hom) = r • (f.hom ⊗ₘ g.hom)
    simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  map_add f f' g := by
    apply InducedCategory.hom_ext
    change (f.hom + f'.hom) ⊗ₘ g.hom = f.hom ⊗ₘ g.hom + f'.hom ⊗ₘ g.hom
    simp [tensorHom_def, Preadditive.add_comp]
  map_add' f g g' := by
    apply InducedCategory.hom_ext
    change f.hom ⊗ₘ (g.hom + g'.hom) = f.hom ⊗ₘ g.hom + f.hom ⊗ₘ g'.hom
    simp [tensorHom_def, Preadditive.comp_add]

/-- The untwisted associator has trivial pentagon defect. -/
theorem homogeneous_defect (hf : γ.IsFaithful) : (γ.homogeneousGrading hf).HasDefect 1 := by
  intro W X Y Z
  simp only [Pi.one_apply, one_smul]
  apply InducedCategory.hom_ext
  change ((α_ W.obj X.obj Y.obj).hom ⊗ₘ 𝟙 Z.obj) ≫ (α_ W.obj (X.obj ⊗ Y.obj) Z.obj).hom ≫
    (𝟙 W.obj ⊗ₘ (α_ X.obj Y.obj Z.obj).hom) = _
  rw [tensorHom_id, id_tensorHom]
  exact pentagon W.obj X.obj Y.obj Z.obj

/-- On the homogeneous objects of a faithful grading, the scalar rescaling
`α' = j • α` satisfies the pentagon iff `j` is a three-cocycle. -/
theorem pentagon_rescale_iff (hf : γ.IsFaithful) (j : G → G → G → kˣ) :
    (∀ Z, ((γ.homogeneousGrading hf).rescale j).PentagonAt Z) ↔ IsAssociatorCocycle j := by
  rw [(γ.homogeneous_defect hf).rescale_pentagon_iff, one_mul]
  exact TensorReassociation.fourDifferential_eq_one_iff j

end CatLib.FusionGrading
