/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:40:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SkeletalCocycle
public import CatLib.Models.GradedVec.Twist.LineAssociator
public import CatLib.Models.GradedVec.LineTensor
public import CatLib.Models.GradedVec.TensorLineVectors
public import CatLib.Models.GradedVec.Twist.Reindex

/-! # The scalar 2-group inside twisted graded vector spaces

The monoidal functor sends `g` to `k_g`, and `r : g ⟶ g` to
`r • 𝟙 k_g`. It uses the basis tensor `1_g ⊗ 1_h` to identify
`k_(gh)` with `k_g ⊗ k_h`. We compute the associator and both
unit constraints, allowing unnormalized cocycles. This generalizes
the basis calculation in `TwistedGradedVec.lineVertex_assoc` to
the universes of 2Vect. See EGNO §§2.3, 2.6.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed
open CategoryTheory MonoidalCategory GradedVec
open Functor.OplaxMonoidal
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u
local instance convolutionStruct (k G : Type u) [Field k] [Group G] :
    MonoidalCategoryStruct (Discrete G ⥤ ModuleCat.{u} k) :=
  (diagramConvolution k G).toMonoidalCategoryStruct

variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
    (hω : IsAssociatorCocycle ω)
local notation "T" => TwistedGradedVec ω hω
local notation "D" => SkeletalCocycle ω hω

/-- The object assigned to `g` is a one-dimensional space in degree `g`. -/
abbrev basis (g : G) : T := line k g

local notation "L" => basis hω

/-- In the chosen basis, the product comparison sends `1_d` to
`1_a ⊗ 1_b` along any specified equality `a*b = d`. -/
def vertex (a b : G) {d : G} (p : a*b = d) : L d ⟶ L a ⊗ L b :=
  fromLine (X := line k a ⊗ line k b)
    (pureTensor (line k a).obj (line k b).obj p (lineVector a) (lineVector b))

instance basis_simple (g : G) : Simple (L g) := simple_line k g

instance vertex_isIso (a b : G) {d : G} (p : a*b = d) : IsIso (vertex hω a b p) := by
  subst d
  have : Simple (L a ⊗ L b) := Simple.of_iso (show L a ⊗ L b ≅ L (a*b) from lineTensorIso k a b)
  apply isIso_of_hom_simple
  intro zero
  let X := line k a ⊗ line k b
  have eq : pureTensor (line k a).obj (line k b).obj rfl
      (lineVector a) (lineVector b) = (0 : X.obj.obj ⟨a*b⟩) := by
    have e := congrArg (fromLineEquiv X (a*b)) zero
    change (fromLine _).hom.app _ (lineVector _) = 0 at e
    rwa [fromLine_vector] at e
  have : Simple X := Simple.of_iso (lineTensorIso k a b)
  apply id_nonzero X
  apply tensorLine_hom_ext
  dsimp only
  rw [eq]
  simp

/-- The ratio between the two triple-product maps is the given anomaly. -/
theorem vertex_assoc (a b c : G) :
    vertex hω (a*b) c rfl ≫ vertex hω a b rfl ▷ L c ≫ (α_ (L a) (L b) (L c)).hom =
      (ω a b c : k) • (vertex hω a (b*c) (mul_assoc a b c).symm ≫ L a ◁ vertex hω b c rfl) := by
  let u : line k (a*b) ⟶ line k a ⊗ line k b := vertex hω a b rfl
  let v : line k (b*c) ⟶ line k b ⊗ line k c := vertex hω b c rfl
  let l : line k (a*b*c) ⟶ line k (a*b) ⊗ line k c := vertex hω (a*b) c rfl
  let r : line k (a*b*c) ⟶ line k a ⊗ line k (b*c) := vertex hω a (b*c) (mul_assoc a b c).symm
  let X := line k a ⊗ line k b ⊗ line k c
  apply (fromLineEquiv X (a*b*c)).injective
  change (twistAssociator ω (line k a).obj (line k b).obj (line k c).obj).hom.app ⟨a*b*c⟩
      ((u.hom ▷ (line k c).obj).app ⟨a*b*c⟩
        (l.hom.app _ (lineVector _))) =
    (ω a b c : k) • (((line k a).obj ◁ v.hom).app ⟨a*b*c⟩
      (r.hom.app _ (lineVector _)))
  simp only [u, v, l, r, vertex, fromLine_vector, whiskerRight_pureTensor, whiskerLeft_pureTensor]
  exact twistAssociator_hom_pureTensor ω (line k a).obj (line k b).obj (line k c).obj
    rfl rfl (lineVector a) (lineVector b) (lineVector c)

/-- The groupoid of scalar lines maps into the linear tensor category. -/
def lines : D ⥤ T where
  obj X := L X.degree
  map f := (f.scalar : k) • eqToHom (congrArg (fun X : D => L X.degree) f.eq)
  map_id X := by simp
  map_comp f g := by
    simp only [CategoricalGroupModel.scalar_comp, Units.val_mul, Linear.smul_comp,
      Linear.comp_smul, eqToHom_trans, smul_smul, mul_comm]

theorem lines_scalar (g : G) (r : kˣ) :
    (lines hω).map (⟨rfl,r⟩ : (⟨g⟩ : D) ⟶ ⟨g⟩) = (r : k) • 𝟙 (L g) := by
  simp [lines]

private theorem map_vertex {X Y : D} (f : X ⟶ Y) (a b : G) (p : a*b = Y.degree) :
    (lines hω).map f ≫ vertex hω a b p =
      (f.scalar : k) • vertex hω a b (p.trans (congrArg (·.degree) f.eq.symm)) := by
  obtain ⟨rfl, r⟩ := f
  simp [lines, Linear.smul_comp]

local notation "U" => Iso.hom (TwistedGradedVec.lineUnitIso ω hω)

private theorem unit_vector :
    (U).hom.app ⟨1⟩ (lineVector (1 : G)) = unitVector (rfl : (1 : G) = 1) := by
  change (lineUnitComponent k (1 : G)).hom (lineVector (1 : G)) = _
  simp [lineUnitComponent, lineVector, unitVector, unitFiberIso, convolutionUnitAtOne]
  rfl

theorem vertex_left (g : G) :
    (λ_ (L g)).inv =
      (ω 1 1 g : k) • (vertex hω 1 g (one_mul g) ≫ (U) ▷ L g) := by
  apply (fromLineEquiv (𝟙_ (GradedVec k G) ⊗ line k g) g).injective
  let l : line k g ⟶ line k 1 ⊗ line k g := vertex hω 1 g (one_mul g)
  let e : (line k (1 : G)).obj ⟶ 𝟙_ (Discrete G ⥤ ModuleCat.{u} k) := (U).hom
  change (twistLeftUnitor ω (line k g).obj).inv.app ⟨g⟩ (lineVector g) =
    (ω 1 1 g : k) • ((e ▷ (line k g).obj).app ⟨g⟩ (l.hom.app _ (lineVector g)))
  have hu : e.app ⟨1⟩ (lineVector (1 : G)) = unitVector (rfl : (1 : G) = 1) :=
    unit_vector hω
  simp only [l, vertex, fromLine_vector, whiskerRight_pureTensor, hu]
  exact twistLeftUnitor_inv_vector ω (line k g).obj rfl g (lineVector g)

theorem vertex_right (g : G) :
    (ρ_ (L g)).inv =
      ((ω g 1 1)⁻¹ : kˣ).val • (vertex hω g 1 (mul_one g) ≫ L g ◁ (U)) := by
  apply (fromLineEquiv (line k g ⊗ 𝟙_ (GradedVec k G)) g).injective
  let l : line k g ⟶ line k g ⊗ line k 1 := vertex hω g 1 (mul_one g)
  let e : (line k (1 : G)).obj ⟶ 𝟙_ (Discrete G ⥤ ModuleCat.{u} k) := (U).hom
  change (twistRightUnitor ω (line k g).obj).inv.app ⟨g⟩ (lineVector g) =
    ((ω g 1 1)⁻¹ : kˣ).val • (((line k g).obj ◁ e).app ⟨g⟩ (l.hom.app _ (lineVector g)))
  have hu : e.app ⟨1⟩ (lineVector (1 : G)) = unitVector (rfl : (1 : G) = 1) :=
    unit_vector hω
  simp only [l, vertex, fromLine_vector, whiskerLeft_pureTensor, hu]
  exact twistRightUnitor_inv_vector ω (line k g).obj rfl g (lineVector g)

/-- The comparison data of the homogeneous lines form a strong
monoidal functor from the skeletal categorical group. -/
instance linesMonoidal : (lines hω).Monoidal := by
  letI : (lines hω).OplaxMonoidal := {
    η := U
    δ X Y := vertex hω X.degree Y.degree rfl
    δ_natural_left := by
      rintro X Y ⟨rfl,r⟩ Z
      rw [map_vertex]
      simp [lines, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
    δ_natural_right := by
      rintro X Y Z ⟨rfl,r⟩
      rw [map_vertex]
      simp [lines, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
    oplax_associativity X Y Z := by
      rw [← Category.assoc ((lines hω).map _), map_vertex, Linear.smul_comp]
      exact vertex_assoc hω X.degree Y.degree Z.degree
    oplax_left_unitality X := by
      rw [← Category.assoc, map_vertex, Linear.smul_comp]
      change _ = (((ω 1 1 X.degree)⁻¹)⁻¹ : kˣ).val • _
      rw [inv_inv]
      exact vertex_left hω X.degree
    oplax_right_unitality X := by
      rw [← Category.assoc, map_vertex, Linear.smul_comp]
      exact vertex_right hω X.degree }
  let : IsIso (η (lines hω)) := (TwistedGradedVec.lineUnitIso ω hω).isIso_hom
  let (X Y : D) : IsIso (δ (lines hω) X Y) := vertex_isIso hω X.degree Y.degree rfl
  exact Functor.Monoidal.ofOplaxMonoidal _

end CatLib.TwoCategory.Pointed
