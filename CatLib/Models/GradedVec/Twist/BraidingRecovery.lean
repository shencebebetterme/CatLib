/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:07:47 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.BraidedClassification
public import CatLib.FusionCategory.Pointed.Classification

/-! # Recovering the abelian cocycle from a braiding on graded spaces

Naturality with maps from a homogeneous line recovers every crossing
from its scalar on two lines. The two categorical hexagons determine
the scalar hexagons by evaluation on three nonzero line vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory MonoidalCategory BraidedCategory
universe u v
set_option backward.isDefEq.respectTransparency false
variable {k G : Type u} [Field k] [CommGroup G] {ω : G → G → G → kˣ} (hω : IsAssociatorCocycle ω)
local notation "V" => TwistedGradedVec ω hω
local notation "L" => line k
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

local instance : MonoidalCategoryStruct (Discrete G ⥤ ModuleCat k) := (diagramConvolution k G).toMonoidalCategoryStruct

variable [BraidedCategory (TwistedGradedVec ω hω)]

theorem exists_line_crossing (a b : G) :
    ∃ s : kˣ, (β_ (show V from L a) (show V from L b)).hom =
      (s : k) • ObjectProperty.homMk (crossing 1 (L a).obj (L b).obj) := by
  let p := β_ (show V from L a) (show V from L b)
  exact exists_unit_smul_iso (C := GradedVec k G)
    (bijective_algebraMap_end_of_iso (lineTensorIso k a b).symm (line_scalars k _))
    p (ObjectProperty.isoMk _ (crossingIso 1 _ _))

/-- The crossing of any two homogeneous vectors is given by the scalar on
the pair of homogeneous lines. -/
theorem braiding_eq_crossing (c : G → G → kˣ)
    (s : ∀ a b : G, (β_ (show V from L a) (show V from L b)).hom =
      (c a b : k) • ObjectProperty.homMk (crossing 1 (L a).obj (L b).obj)) (X Y : V) :
    (β_ X Y).hom.hom = crossing c X.obj Y.obj := by
  apply homogeneousTensor_ext
  intro a b x y
  let f : (show V from L a) ⟶ X := fromLine x
  let g : (show V from L b) ⟶ Y := fromLine y
  have fx : f.hom.app ⟨a⟩ (lineVector a) = x := fromLine_vector x
  have gy : g.hom.app ⟨b⟩ (lineVector b) = y := fromLine_vector y
  have e := congrArg (fun p : (show V from L a) ⊗ (show V from L b) ⟶ Y ⊗ X =>
    p.hom.app ⟨a*b⟩ (pureTensor _ _ rfl (lineVector a) (lineVector b))) (braiding_naturality f g)
  rw [s a b] at e
  change (β_ X Y).hom.hom.app _ ((f.hom ⊗ₘ g.hom).app _ _) =
    (g.hom ⊗ₘ f.hom).app _ ((c a b : k) • (crossing 1 _ _).app _ _) at e
  refine Eq.trans ?_ (crossing_pure c X.obj Y.obj rfl x y).symm
  simp only [tensorHom_pureTensor, fx, gy, crossing_pure, Pi.one_apply,
    Units.val_one, one_smul, map_smul] at e
  exact e

omit [CommGroup G] in
private theorem vector_ne (a : G) : lineVector (k := k) a ≠ 0 := by
  exact (lineSelf k a).toLinearEquiv.symm.map_ne_zero_iff.mpr one_ne_zero

private theorem right_scalars {a b c g s t : G} (p : b*c=s) (q : b*c=t)
    (r : a*s=g) (l : a*t=g) {x y : k}
    (h : x • pureTensor (L a).obj ((L b).obj ⊗ (L c).obj) r (lineVector a)
          (pureTensor _ _ p (lineVector b) (lineVector c)) =
      y • pureTensor (L a).obj ((L b).obj ⊗ (L c).obj) l (lineVector a)
          (pureTensor _ _ q (lineVector b) (lineVector c))) : x = y := by
  subst s; subst t
  apply smul_left_injective k _ h
  change lineLeftFiber _ r (lineLeftFiber _ rfl (lineVector c)) ≠ 0
  exact ((lineLeftFiber _ r).map_ne_zero_iff.mpr ((lineLeftFiber _ rfl).map_ne_zero_iff.mpr (vector_ne c)))

private theorem left_scalars {a b c g s t : G} (p : a*b=s) (q : a*b=t)
    (r : s*c=g) (l : t*c=g) {x y : k}
    (h : x • pureTensor ((L a).obj ⊗ (L b).obj) (L c).obj r
          (pureTensor _ _ p (lineVector a) (lineVector b)) (lineVector c) =
      y • pureTensor ((L a).obj ⊗ (L b).obj) (L c).obj l
          (pureTensor _ _ q (lineVector a) (lineVector b)) (lineVector c)) : x = y := by
  subst s; subst t
  apply smul_left_injective k _ h
  change lineRightFiber _ r (lineLeftFiber _ rfl (lineVector b)) ≠ 0
  exact ((lineRightFiber _ r).map_ne_zero_iff.mpr ((lineLeftFiber _ rfl).map_ne_zero_iff.mpr (vector_ne b)))

/-- Recover the precise scalar laws from an actual braiding. -/
theorem laws_of_crossing (c : G → G → kˣ) (s : ∀ X Y : V, (β_ X Y).hom.hom = crossing c X.obj Y.obj) :
    AbelianThreeCocycle.Laws ω c := by
  refine ⟨hω, fun a b d => ?_, fun a b d => ?_⟩
  · let X : V := L a
    let Y : V := L b
    let Z : V := L d
    let v := pureTensor (X.obj ⊗ Y.obj) Z.obj rfl
      (pureTensor X.obj Y.obj rfl (lineVector a) (lineVector b)) (lineVector d)
    have e := congrArg (fun p : (X ⊗ Y) ⊗ Z ⟶ Y ⊗ (Z ⊗ X) => p.hom.app ⟨a*b*d⟩ v)
      (BraidedCategory.hexagon_forward X Y Z)
    change (twistAssociator ω Y.obj Z.obj X.obj).hom.app _ ((β_ X (Y ⊗ Z)).hom.hom.app _
      ((twistAssociator ω X.obj Y.obj Z.obj).hom.app _ v)) =
      (Y.obj ◁ (β_ X Z).hom.hom).app _ ((twistAssociator ω Y.obj X.obj Z.obj).hom.app _
        (((β_ X Y).hom.hom ▷ Z.obj).app _ v)) at e
    simp only [s] at e
    change (twistAssociator ω Y.obj Z.obj X.obj).hom.app _ ((crossing c X.obj (Y.obj ⊗ Z.obj)).app _
      ((twistAssociator ω X.obj Y.obj Z.obj).hom.app _ v)) =
      (Y.obj ◁ crossing c X.obj Z.obj).app _ ((twistAssociator ω Y.obj X.obj Z.obj).hom.app _
        ((crossing c X.obj Y.obj ▷ Z.obj).app _ v)) at e
    simp only [v, twistAssociator_hom_pureTensor, crossing_pure, whiskerRight_pureTensor,
      whiskerLeft_pureTensor, pureTensor_smul_left, pureTensor_smul_right, map_smul, smul_smul] at e
    apply Units.ext
    simpa only [Units.val_mul, mul_comm, mul_left_comm, mul_assoc] using right_scalars (a := b) (b := d) (c := a) _ _ _ _ e
  · let X : V := L a
    let Y : V := L b
    let Z : V := L d
    let v := pureTensor X.obj (Y.obj ⊗ Z.obj) rfl (lineVector a)
      (pureTensor Y.obj Z.obj rfl (lineVector b) (lineVector d))
    have e := congrArg (fun p : X ⊗ (Y ⊗ Z) ⟶ (Z ⊗ X) ⊗ Y => p.hom.app ⟨a*(b*d)⟩ v)
      (BraidedCategory.hexagon_reverse X Y Z)
    change (twistAssociator ω Z.obj X.obj Y.obj).inv.app _ ((β_ (X ⊗ Y) Z).hom.hom.app _
      ((twistAssociator ω X.obj Y.obj Z.obj).inv.app _ v)) =
      ((β_ X Z).hom.hom ▷ Y.obj).app _ ((twistAssociator ω X.obj Z.obj Y.obj).inv.app _
        ((X.obj ◁ (β_ Y Z).hom.hom).app _ v)) at e
    simp only [s] at e
    change (twistAssociator ω Z.obj X.obj Y.obj).inv.app _ ((crossing c (X.obj ⊗ Y.obj) Z.obj).app _
      ((twistAssociator ω X.obj Y.obj Z.obj).inv.app _ v)) =
      (crossing c X.obj Z.obj ▷ Y.obj).app _ ((twistAssociator ω X.obj Z.obj Y.obj).inv.app _
        ((X.obj ◁ crossing c Y.obj Z.obj).app _ v)) at e
    simp only [v, twistAssociator_inv_pureTensor, crossing_pure, whiskerRight_pureTensor,
      whiskerLeft_pureTensor, pureTensor_smul_left, pureTensor_smul_right, map_smul, smul_smul] at e
    apply Units.ext
    simpa only [Units.val_mul, mul_comm, mul_left_comm, mul_assoc] using left_scalars (a := d) (b := a) (c := b) _ _ _ _ e

/-- Every braiding on an arbitrary cocycle-twisted graded category comes
from an abelian cocycle; its associator stays fixed. -/
theorem exists_braiding_cocycle :
    ∃ (c : G → G → kˣ) (h : AbelianThreeCocycle.Laws ω c),
      ∀ X Y : V, (β_ X Y).hom = (twistedBraiding h |>.braiding X Y).hom := by
  choose c s using exists_line_crossing hω
  have b := braiding_eq_crossing hω c s
  exact ⟨c, laws_of_crossing hω c b, fun X Y => ObjectProperty.hom_ext _ (b X Y)⟩

end CatLib.GradedVec
