/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:32:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BlockDescent
public import CatLib.FusionCategory.Frobenius.FixedBlocks

/-! # Block coordinates induced by a strong monoidal functor

For §6, use frames of simple summands in the source. Their images give
frames in the target even when the image of a simple is reducible. The
transition matrices compare the presentation of a product word with
the tensor product of the individual presentations. Both matrices have
uniformly bounded entries by composition and tensoring in the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type*} [Field k] {D C : Type*} [Category* D] [Category* C]
    [FusionCategory k D] [FusionCategory k C] {I : Type*} {J : I → D}
    {F : D ⥤ C} [F.Additive] [F.Linear k] [F.Monoidal]
    {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {v : AbsoluteValue k ℝ≥0} {A B : C}

/-- Apply an additive functor to a frame and transport along a presentation. -/
def BlockFrame.image {X : D} (a : BlockFrame J X) (F : D ⥤ C) [F.Additive]
    (e : F.obj X ≅ A) : BlockFrame (F.obj ∘ J) A where
  size := a.size
  label := a.label
  ι i := F.map (a.ι i) ≫ e.hom
  π i := e.inv ≫ F.map (a.π i)
  diag i := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp, a.diag, F.map_id]
    rfl
  off i j h := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp, a.off i j h, F.map_zero]
  total := by
    simp only [Category.assoc, ← F.map_comp_assoc, ← Preadditive.sum_comp,
      ← Preadditive.comp_sum, ← F.map_sum, a.total, F.map_id, Category.id_comp,
      Iso.inv_hom_id]

/-- Source data for §6. A word has a specified presentation. The comparison
between the presentation of a tensor product and the tensor product of the
presentations lifts to a norm-one isomorphism in the source. -/
structure SourceFrames (F : D ⥤ C) [F.Monoidal] (J : I → D)
    (s : WordMoves Word) (v : AbsoluteValue k ℝ≥0) where
  simple : ∀ i, Simple (J i)
  distinct : ∀ i j, (J i ≅ J j) → i = j
  r : ∀ ⦃X Y : D⦄, (X ⟶ Y) → ℝ≥0
  scalar_id : ∀ i (a : k), r (a • 𝟙 (J i)) = v a
  comp_le : ∀ {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z), r (f ≫ g) ≤ r f * r g
  tensor_le : ∀ {X Y U V : D} (f : X ⟶ Y) (g : U ⟶ V), r (f ⊗ₘ g) ≤ r f * r g
  frame : ∀ X, BlockFrame J X
  K : ℝ≥0
  one_le : 1 ≤ K
  col : ∀ X i, r ((frame X).ι i) ≤ 1
  row : ∀ X i, r ((frame X).π i) ≤ K
  src : ∀ ⦃A⦄, Word A → D
  iso : ∀ ⦃A⦄ (ha : Word A), F.obj (src ha) ≅ A
  join : ∀ ⦃A B⦄ (ha : Word A) (hb : Word B), src (s.tensor ha hb) ≅ src ha ⊗ src hb
  join_hom : ∀ ⦃A B⦄ (ha : Word A) (hb : Word B), r (join ha hb).hom ≤ 1
  join_inv : ∀ ⦃A B⦄ (ha : Word A) (hb : Word B), r (join ha hb).inv ≤ 1
  map_join : ∀ ⦃A B⦄ (ha : Word A) (hb : Word B),
    F.map (join ha hb).hom = (iso (s.tensor ha hb)).hom ≫
      ((iso ha).inv ⊗ₘ (iso hb).inv) ≫ μ F (src ha) (src hb)
  lift : ∀ ⦃A B⦄ (ha : Word A) (hb : Word B) (f : A ⟶ B), s.good f →
    ∃ g : src ha ⟶ src hb, r g ≤ 1 ∧ F.map g = (iso ha).hom ≫ f ≫ (iso hb).inv

namespace SourceFrames

variable (d : SourceFrames F J s v) (t : BlockNorm (F.obj ∘ J) p v)

/-- The target frame uses the images of the chosen columns and rows. -/
def image : WordFrame Word (F.obj ∘ J) p v where
  toBlockNorm := t
  frame {_} ha := (d.frame (d.src ha)).image F (d.iso ha)

/-- Fixed decompositions of products of two blocks, via the tensorator. -/
def split (i j : I) : BlockFrame (F.obj ∘ J) ((F.obj ∘ J) i ⊗ (F.obj ∘ J) j) :=
  (d.frame (J i ⊗ J j)).image F (μIso F (J i) (J j)).symm

omit [F.Additive] [F.Linear k] in
theorem map_join_inv (ha : Word A) (hb : Word B) :
    F.map (d.join ha hb).inv = δ F (d.src ha) (d.src hb) ≫
      ((d.iso ha).hom ⊗ₘ (d.iso hb).hom) ≫ (d.iso (s.tensor ha hb)).inv := by
  apply (cancel_epi (F.map (d.join ha hb).hom)).mp
  rw [← F.map_comp, Iso.hom_inv_id, F.map_id, d.map_join]
  simp only [Category.assoc, μ_δ_assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
    id_tensorHom_id, Category.id_comp, Iso.hom_inv_id]

omit [F.Additive] [F.Linear k] in
theorem map_column (ha : Word A) (hb : Word B) {X Y Z T : D}
    (a : X ⟶ d.src (s.tensor ha hb)) (x : d.src ha ⟶ Y) (y : d.src hb ⟶ Z)
    (b : Y ⊗ Z ⟶ T) :
    (F.map a ≫ (d.iso (s.tensor ha hb)).hom) ≫
      (((d.iso ha).inv ≫ F.map x) ⊗ₘ ((d.iso hb).inv ≫ F.map y)) ≫
      μ F Y Z ≫ F.map b =
    F.map (a ≫ (d.join ha hb).hom ≫ (x ⊗ₘ y) ≫ b) := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, μ_natural_assoc,
    F.map_comp, F.map_comp, F.map_comp, d.map_join]
  simp only [Category.assoc]

omit [F.Additive] [F.Linear k] in
theorem map_row (ha : Word A) (hb : Word B) {X Y Z T : D}
    (a : X ⟶ Y ⊗ Z) (x : Y ⟶ d.src ha) (y : Z ⟶ d.src hb)
    (b : d.src (s.tensor ha hb) ⟶ T) :
    (F.map a ≫ δ F Y Z) ≫
      ((F.map x ≫ (d.iso ha).hom) ⊗ₘ (F.map y ≫ (d.iso hb).hom)) ≫
      (d.iso (s.tensor ha hb)).inv ≫ F.map b =
    F.map (a ≫ (x ⊗ₘ y) ≫ (d.join ha hb).inv ≫ b) := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, δ_natural_assoc,
    F.map_comp, F.map_comp, F.map_comp, d.map_join_inv]
  simp only [Category.assoc]

section Estimates
variable {M : ℝ≥0} (hM : ∀ {i j} (a : J i ⟶ J j), t.q (F.map a) ≤ M * d.r a)
include hM

omit [F.Linear k] in
/-- Entries from the chosen product presentation to the tensor decomposition. -/
theorem column_le (ha : Word A) (hb : Word B) (a i j r) :
    (d.image t).q (((d.image t).frame (s.tensor ha hb)).ι a ≫
      (((d.image t).frame ha).π i ⊗ₘ ((d.image t).frame hb).π j) ≫
      (d.split (((d.image t).frame ha).label i) (((d.image t).frame hb).label j)).π r) ≤
      M * d.K ^ 3 := by
  simp only [image, BlockFrame.image, split, Iso.symm_inv, μIso_hom]
  rw [d.map_column]
  refine (hM _).trans (mul_le_mul_right ?_ _)
  refine (d.comp_le _ _).trans ((mul_le_of_le_one_left bot_le (d.col _ _)).trans ?_)
  refine (d.comp_le _ _).trans ((mul_le_of_le_one_left bot_le (d.join_hom ha hb)).trans ?_)
  refine (d.comp_le _ _).trans ?_
  rw [pow_succ, sq]
  exact mul_le_mul' ((d.tensor_le _ _).trans (mul_le_mul' (d.row _ _) (d.row _ _))) (d.row _ _)

omit [F.Linear k] in
/-- Entries in the reverse direction cost only one dual row. -/
theorem row_le (ha : Word A) (hb : Word B) (a i j r) :
    (d.image t).q ((d.split (((d.image t).frame ha).label i)
      (((d.image t).frame hb).label j)).ι r ≫
      (((d.image t).frame ha).ι i ⊗ₘ ((d.image t).frame hb).ι j) ≫
      ((d.image t).frame (s.tensor ha hb)).π a) ≤ M * d.K := by
  simp only [image, BlockFrame.image, split, Iso.symm_hom, μIso_inv]
  rw [d.map_row]
  refine (hM _).trans (mul_le_mul_right ?_ _)
  refine (d.comp_le _ _).trans ?_
  refine (mul_le_of_le_one_left bot_le (d.col _ _)).trans ?_
  refine (d.comp_le _ _).trans ?_
  have hc := (d.tensor_le ((d.frame (d.src ha)).ι i) ((d.frame (d.src hb)).ι j)).trans
    ((mul_le_mul' (d.col _ _) (d.col _ _)).trans_eq (one_mul _))
  refine (mul_le_of_le_one_left bot_le hc).trans ?_
  exact (d.comp_le _ _).trans ((mul_le_of_le_one_left bot_le (d.join_inv ha hb)).trans (d.row _ _))

omit [F.Linear k] in
/-- More generally the lifted coordinate estimate holds before restricting
the source map to the unit ball. -/
theorem lift_le (ha : Word A) (hb : Word B) {f : A ⟶ B} (g : d.src ha ⟶ d.src hb)
    (h : F.map g = (d.iso ha).hom ≫ f ≫ (d.iso hb).inv) :
    (d.image t).b f ≤ M * (d.r g * d.K) := by
  rw [(d.image t).b_le_iff ha hb]
  intro i j
  simp only [BlockFrame.entry, image, BlockFrame.image, Category.assoc]
  have h' := reassoc_of% h
  rw [← h', ← F.map_comp, ← F.map_comp]
  refine (hM _).trans (mul_le_mul_right ?_ _)
  refine (d.comp_le _ _).trans ((mul_le_of_le_one_left bot_le (d.col _ _)).trans ?_)
  exact (d.comp_le _ _).trans (mul_le_mul_right (d.row _ _) _)

omit [F.Linear k] in
theorem good_le {f : A ⟶ B} (h : s.good f) : (d.image t).b f ≤ M * d.K := by
  by_cases ha : Word A
  · by_cases hb : Word B
    · obtain ⟨g, hg, he⟩ := d.lift ha hb f h
      exact (d.lift_le t hM ha hb g he).trans
        (mul_le_mul_right (mul_le_of_le_one_left bot_le hg) _)
    · simp [WordFrame.b, hb]
  · simp [WordFrame.b, ha]

end Estimates

variable [IsAlgClosed k] [Fintype I]

/-- It suffices to bound the target identities. Every source block map
is zero or a scalar multiple of the identity of a simple object. -/
theorem map_bound : ∃ M : ℝ≥0, ∀ {i j} (a : J i ⟶ J j), t.q (F.map a) ≤ M * d.r a := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => t.q (𝟙 ((F.obj ∘ J) i))
  refine ⟨M, ?_⟩
  intro i j a
  by_cases ha : a = 0
  · rw [ha, F.map_zero, t.zero]
    exact bot_le
  let : Simple (J i) := d.simple i
  let : Simple (J j) := d.simple j
  have := isIso_of_hom_simple ha
  obtain rfl := d.distinct i j (asIso a)
  let x := Semisimple.simpleScalar k (J i) a
  have hx : x • 𝟙 (J i) = a := Semisimple.simpleScalar_smul_id k a
  rw [← hx, d.scalar_id, F.map_smul, F.map_id, t.scalar, mul_comm]
  exact mul_le_mul_left (hM i) _

/-- Use the fixed-block construction with the image frames. -/
def target (p : PivotalStructure C) (hv : IsNonarchimedean v) :
    WordFrame Word (F.obj ∘ J) p v :=
  d.image (BlockNorm.ofFinite (F.obj ∘ J) p v hv)

/-- One bound for the fixed tensor tables, both changes of coordinates
and all images of integral source maps. -/
theorem exists_bounds (p : PivotalStructure C) (hv : IsNonarchimedean v) :
    let w := d.target p hv
    ∃ R : ℝ≥0,
      (∀ {i j l m : I} (x : F.obj (J i) ⟶ F.obj (J j)) (y : F.obj (J l) ⟶ F.obj (J m)) r u,
        w.q ((d.split i l).entry (d.split j m) (x ⊗ₘ y) r u) ≤ R * (w.q x * w.q y)) ∧
      (∀ {U V} (hu : Word U) (hw : Word V) a i j r,
        w.q ((w.frame (s.tensor hu hw)).ι a ≫ ((w.frame hu).π i ⊗ₘ (w.frame hw).π j) ≫
          (d.split ((w.frame hu).label i) ((w.frame hw).label j)).π r) ≤ R) ∧
      (∀ {U V} (hu : Word U) (hw : Word V) a i j r,
        w.q ((d.split ((w.frame hu).label i) ((w.frame hw).label j)).ι r ≫
          ((w.frame hu).ι i ⊗ₘ (w.frame hw).ι j) ≫ (w.frame (s.tensor hu hw)).π a) ≤ R) ∧
      (∀ {U V} {f : U ⟶ V}, s.good f → w.b f ≤ R) := by
  let t := BlockNorm.ofFinite (F.obj ∘ J) p v hv
  obtain ⟨M, hM⟩ := d.map_bound t
  obtain ⟨L, hL⟩ := BlockNorm.ofFinite_tensor_le (F.obj ∘ J) p v hv d.split
  let R := max L (max (M * d.K ^ 3) (M * d.K))
  have hc : M * d.K ^ 3 ≤ R := le_max_of_le_right (le_max_left _ _)
  have hr : M * d.K ≤ R := le_max_of_le_right (le_max_right _ _)
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro i j l m x y r u
    exact (hL x y r u).trans (mul_le_mul_left (le_max_left _ _) _)
  · intro U V hu hw a i j r
    exact (d.column_le t hM hu hw a i j r).trans hc
  · intro U V hu hw a i j r
    exact (d.row_le t hM hu hw a i j r).trans hr
  · intro U V f hf
    exact (d.good_le t hM hf).trans hr

/-- All the estimates (6.2) from source data and lifts of the structural maps. -/
theorem exists_coordinates (p : PivotalStructure C) (hv : IsNonarchimedean v)
    (cup : ∀ {U}, Word U → s.good (η_ U (Uᘁ)))
    (eval : ∀ {U}, Word U → s.good (ε_ U (Uᘁ)))
    (leftInv : ∀ {U}, Word U → s.good (λ_ U).inv)
    (right : ∀ {U}, Word U → s.good (ρ_ U).hom)
    (rightInv : ∀ {U}, Word U → s.good (ρ_ U).inv)
    (cap : ∀ {U}, Word U → s.good (FusionCenter.pivotalCap p U)) :
    ∃ w : WordCoordinates s p v, ∀ {U V} (f : U ⟶ V), w.b f = (d.target p hv).b f := by
  obtain ⟨R, table, col, row, good⟩ := d.exists_bounds p hv
  exact ⟨(d.target p hv).coordinates s d.split R table col row good
    cup eval leftInv right rightInv cap, fun _ => rfl⟩

end SourceFrames
end CatLib.Frobenius
