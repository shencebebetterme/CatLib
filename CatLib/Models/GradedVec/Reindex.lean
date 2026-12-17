/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:40:37 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Gauge
public import CatLib.Models.GradedVec.UnitVectors
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-! # Relabeling the homogeneous components of graded vector spaces

Pullback along an equivalence e : G ≃ H sends an H-graded space X to the space
with degree-g part X_{e(g)}. If e preserves multiplication, this identifies the
summand indexed by (a,b) in convolution with the summand indexed by (e(a),e(b)).
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct
universe u
variable {G H k : Type u} [Field k]

/-- The degree-g part of the pullback of X is X_{e(g)}. -/
abbrev reindexDiagram (e : G ≃ H) (X : Discrete H ⥤ ModuleCat.{u} k) :
    Discrete G ⥤ ModuleCat.{u} k := (Discrete.equivalence e).functor ⋙ X

/-- Relabeling along G ≃ H preserves finiteness of the support and of each homogeneous component. -/
def reindex (e : G ≃ H) : GradedVec k H ≌ GradedVec k G := by
  refine (Discrete.equivalence e).symm.congrLeft.congrFullSubcategory (funext fun X => propext ?_)
  change (Set.Finite (e ⁻¹' support k H X) ∧ ∀ a : G, Module.Finite k (X.obj ⟨e a⟩)) ↔ _
  constructor
  · rintro ⟨hs, hd⟩
    refine ⟨?_, fun b => ?_⟩
    · simpa using hs.image e
    · obtain ⟨a, rfl⟩ := e.surjective b
      exact hd a
  · rintro ⟨hs, hd⟩
    exact ⟨hs.preimage e.injective.injOn, fun a => hd (e a)⟩

instance reindexLinear (e : G ≃ H) : (reindex (k := k) e).functor.Linear k where
  map_smul _ _ := rfl

variable [Group G] [Group H] (e : G ≃* H)
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "R" => reindexDiagram e.toEquiv
variable (X Y : Discrete H ⥤ ModuleCat.{u} k)

/-- A homogeneous tensor x ⊗ y on the G side maps to the same pure tensor in degrees e(a),e(b). -/
def reindexTensorHom : R X ⊗ R Y ⟶ R (X ⊗ Y) :=
  Discrete.natTrans fun ⟨g⟩ => convolutionDesc (R X) (R Y) fun a b h =>
    convolutionι X Y (e a) (e b) (e g) ((e.map_mul a b).symm.trans (congrArg e h))

@[simp] theorem reindexTensorHom_pure {a b g : G} (p : a*b = g)
    (x : X.obj ⟨e a⟩) (y : Y.obj ⟨e b⟩) :
    (reindexTensorHom e X Y).app ⟨g⟩ (pureTensor (R X) (R Y) p x y) =
      pureTensor X Y ((e.map_mul _ _).symm.trans (congrArg e p)) x y := by
  change convolutionDesc (R X) (R Y) _ (pureTensor (R X) (R Y) p x y) = _
  apply desc_pure

/-- The summand of convolution in degrees e(a),e(b) maps back into the summand in degrees a,b. -/
def reindexTensorInv : R (X ⊗ Y) ⟶ R X ⊗ R Y :=
  Discrete.natTrans fun ⟨g⟩ =>
    let P (a b : H) := (a * b = e g) → (X.obj ⟨a⟩ ⊗ Y.obj ⟨b⟩ ⟶ (R X ⊗ R Y).obj ⟨g⟩)
    convolutionDesc X Y ((Equiv.piCongrLeft (fun a => ∀ b, P a b) e.toEquiv) fun a =>
      (Equiv.piCongrLeft (P (e a)) e.toEquiv) fun b h =>
        convolutionι (R X) (R Y) a b g (e.injective ((e.map_mul _ _).trans h)))

@[simp] theorem reindexTensorInv_pure {a b g : G} (p : e a * e b = e g)
    (x : X.obj ⟨e a⟩) (y : Y.obj ⟨e b⟩) :
    (reindexTensorInv e X Y).app ⟨g⟩ (pureTensor X Y p x y) =
      pureTensor (R X) (R Y) (e.injective ((e.map_mul _ _).trans p)) x y := by
  change convolutionDesc X Y _ (pureTensor X Y p x y) = _
  rw [desc_pure]
  erw [Equiv.piCongrLeft_apply_apply _ e.toEquiv _ a, Equiv.piCongrLeft_apply_apply _ e.toEquiv _ b]
  rfl

/-- Relabeling by a group isomorphism commutes with convolution, R(X) ⊗ R(Y) ≅ R(X ⊗ Y). -/
def reindexTensorIso : R X ⊗ R Y ≅ R (X ⊗ Y) where
  hom := reindexTensorHom e X Y
  inv := reindexTensorInv e X Y
  hom_inv_id := by
    apply homogeneousTensor_ext
    intro a b x y
    change (reindexTensorInv e X Y).app _ ((reindexTensorHom e X Y).app _ (pureTensor (R X) (R Y) rfl x y)) = _
    rw [reindexTensorHom_pure, reindexTensorInv_pure]
    rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext ⟨g⟩
    apply ModuleCat.hom_ext
    ext v
    induction v using convolution_induction X Y (e g) with
    | zero => simp
    | add _ _ hx hy => simp_all
    | pure a b p x y =>
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      change (reindexTensorHom e X Y).app _ ((reindexTensorInv e X Y).app _ (pureTensor X Y p x y)) = _
      rw [reindexTensorInv_pure, reindexTensorHom_pure]
      rfl

/-- The tensor unit is preserved by regrading, with the canonical element 1 mapped to 1. -/
def reindexUnitIso : 𝟙_ (Discrete G ⥤ ModuleCat k) ≅ R (𝟙_ (Discrete H ⥤ ModuleCat k)) :=
  Discrete.natIso fun ⟨g⟩ => by
    classical
    by_cases hg : g = 1
    · exact unitFiberIso hg ≪≫ (unitFiberIso (by rw [hg, map_one] : e g = 1)).symm
    · exact (convolutionUnit_isZero k G g hg).iso
        (convolutionUnit_isZero k H (e g) (by simpa using hg))

@[simp] theorem reindexUnitIso_vector :
    (reindexUnitIso (k := k) e).hom.app ⟨1⟩ (unitVector (G := G) rfl) = unitVector e.map_one := by
  classical
    change ((reindexUnitIso (k := k) e).app ⟨1⟩).hom _ = _
  rw [reindexUnitIso, Discrete.natIso_app]
  simp [unitVector]

end CatLib.GradedVec
