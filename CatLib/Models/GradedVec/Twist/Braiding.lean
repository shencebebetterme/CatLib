/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:01:26 +08:00
-/
module

public import CatLib.GroupTheory.AbelianThreeCocycle
public import CatLib.Models.GradedVec.Twist.Gauge
public import CatLib.Models.GradedVec.Twist.ConjugationTensor

/-! # Braided cocycle-twisted graded vector spaces

The homogeneous crossing sends xₐ ⊗ yᵦ to c(a,b) yᵦ ⊗ xₐ.
The two hexagons, including their associator factors, are checked on
three homogeneous vectors. The grading group may be infinite.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory MonoidalCategory
universe u
variable {k G : Type u} [Field k] [CommGroup G]
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "D" => Discrete G ⥤ ModuleCat k

/-- The homogeneous weighted interchange of the convolution factors. -/
def crossing (c : G → G → kˣ) (X Y : D) : X ⊗ Y ⟶ Y ⊗ X :=
  Discrete.natTrans fun ⟨g⟩ => convolutionDesc X Y fun a b p =>
    (c a b : k) • ((β_ (X.obj ⟨a⟩) (Y.obj ⟨b⟩)).hom ≫
      convolutionι Y X b a g ((mul_comm b a).trans p))

@[simp] theorem crossing_pure (c : G → G → kˣ) (X Y : D) {a b g : G}
    (p : a*b=g) (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) :
    (crossing c X Y).app ⟨g⟩ (pureTensor X Y p x y) =
      (c a b : k) • pureTensor Y X ((mul_comm b a).trans p) y x := by
  change convolutionDesc X Y _ _ = _
  rw [desc_pure]
  rfl

def crossingIso (c : G → G → kˣ) (X Y : D) : X ⊗ Y ≅ Y ⊗ X where
  hom := crossing c X Y
  inv := crossing (fun b a => (c a b)⁻¹) Y X
  hom_inv_id := by apply homogeneousTensor_ext; intros; simp [smul_smul]
  inv_hom_id := by apply homogeneousTensor_ext; intros; simp [smul_smul]

private theorem nested_right (X Y Z : D) {a b c s t g : G}
    (p : b*c=s) (q : b*c=t) (r : a*s=g) (l : a*t=g)
    (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) (z : Z.obj ⟨c⟩) :
    pureTensor X (Y ⊗ Z) r x (pureTensor Y Z p y z) =
      pureTensor X (Y ⊗ Z) l x (pureTensor Y Z q y z) := by subst s; subst t; rfl

private theorem nested_left (X Y Z : D) {a b c s t g : G}
    (p : a*b=s) (q : a*b=t) (r : s*c=g) (l : t*c=g)
    (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) (z : Z.obj ⟨c⟩) :
    pureTensor (X ⊗ Y) Z r (pureTensor X Y p x y) z =
      pureTensor (X ⊗ Y) Z l (pureTensor X Y q x y) z := by subst s; subst t; rfl

variable {ω : G → G → G → kˣ} {c : G → G → kˣ} (h : AbelianThreeCocycle.Laws ω c)

include h in
theorem crossing_hexagon_forward (X Y Z : D) :
    (twistAssociator ω X Y Z).hom ≫ crossing c X (Y ⊗ Z) ≫ (twistAssociator ω Y Z X).hom =
      crossing c X Y ▷ Z ≫ (twistAssociator ω Y X Z).hom ≫ Y ◁ crossing c X Z := by
  apply leftTriple_ext
  intro a b d x y z
  dsimp only
  simp only [NatTrans.comp_app, ModuleCat.comp_apply, twistAssociator_hom_pureTensor,
    crossing_pure, whiskerRight_pureTensor, whiskerLeft_pureTensor, pureTensor_smul_left,
    pureTensor_smul_right, map_smul, smul_smul]
  apply congrArg₂ (· • ·)
  · simpa only [Units.val_mul, mul_comm, mul_left_comm, mul_assoc] using
      congrArg Units.val (h.hexagon_right a b d)
  · apply nested_right

include h in
theorem crossing_hexagon_reverse (X Y Z : D) :
    (twistAssociator ω X Y Z).inv ≫ crossing c (X ⊗ Y) Z ≫ (twistAssociator ω Z X Y).inv =
      X ◁ crossing c Y Z ≫ (twistAssociator ω X Z Y).inv ≫ crossing c X Z ▷ Y := by
  apply (cancel_epi (α_ X Y Z).hom).mp
  apply leftTriple_ext
  intro a b d x y z
  dsimp only
  simp only [NatTrans.comp_app, ModuleCat.comp_apply, associator_hom_pureTensor,
    twistAssociator_inv_pureTensor, crossing_pure, whiskerRight_pureTensor, whiskerLeft_pureTensor,
    pureTensor_smul_left, pureTensor_smul_right, map_smul, smul_smul]
  apply congrArg₂ (· • ·)
  · simpa only [Units.val_mul, mul_comm, mul_left_comm, mul_assoc] using
      congrArg Units.val (h.hexagon_left a b d)
  · apply nested_left

/-- The actual Mathlib braiding on the given finite-dimensional twisted
graded spaces; different cocycles can braid the same monoidal category. -/
@[instance_reducible] def twistedBraiding : BraidedCategory (TwistedGradedVec ω h.pentagon) where
  braiding X Y := ObjectProperty.isoMk _ (crossingIso c X.obj Y.obj)
  braiding_naturality_right X _ _ f := by
    apply ObjectProperty.hom_ext
    apply homogeneousTensor_ext
    intro a b x y
    change (crossing c _ _).app _ ((X.obj ◁ f.hom).app _ _) = (f.hom ▷ X.obj).app _
      ((crossing c _ _).app _ _)
    simp only [whiskerLeft_pureTensor, crossing_pure, map_smul, whiskerRight_pureTensor]
  braiding_naturality_left f Z := by
    apply ObjectProperty.hom_ext
    apply homogeneousTensor_ext
    intro a b x y
    change (crossing c _ _).app _ ((f.hom ▷ Z.obj).app _ _) = (Z.obj ◁ f.hom).app _
      ((crossing c _ _).app _ _)
    simp only [whiskerRight_pureTensor, crossing_pure, map_smul, whiskerLeft_pureTensor]
  hexagon_forward X Y Z := ObjectProperty.hom_ext _ (crossing_hexagon_forward h X.obj Y.obj Z.obj)
  hexagon_reverse X Y Z := ObjectProperty.hom_ext _ (crossing_hexagon_reverse h X.obj Y.obj Z.obj)

end CatLib.GradedVec
