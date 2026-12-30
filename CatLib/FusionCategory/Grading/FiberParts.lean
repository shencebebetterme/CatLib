/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:35:43 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SupportPartition
public import CatLib.FusionCategory.Grading.Coarsening
public import CatLib.FusionCategory.Grading.HomogeneousPart
public import CatLib.FusionCategory.Grading.DegreeSupport
public import CatLib.FusionCategory.Dimension.FiniteSum
import CatLib.FusionCategory.Dimension.TensorFunctor

/-! # Homogeneous parts under a change of grading group

Only the degrees occurring on a simple object have to be listed in
each fiber. In particular the original group, the target group and the
kernel of the change of grading may all be infinite.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory Limits Semisimple
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {k I G H : Type*} [Field k] [IsAlgClosed k] [Group G] [Group H]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)

theorem blocks_disjoint (d : I ↪ G) :
    Pairwise fun x y => Disjoint {i | γ.degree i = d x} {i | γ.degree i = d y} :=
  fun _ _ ne => Set.disjoint_left.mpr fun _ hx hy => ne (d.injective (hx.symm.trans hy))

local notation "ss" => IsMultifusionCategory.semisimple (C := C) k

/-- The occurring degrees give an orthogonal resolution of the identity. -/
theorem sum_degreeProjector [Fintype γ.support] (X : C) :
    ∑ g : γ.support, (γ.degreeProjector g.val).app X = 𝟙 X := by
  let d : γ.support ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  have full : ∀ i : SimpleClass C, i ∈ (Set.univ : Set (SimpleClass C)) ↔ ∃ g, γ.degree i = d g :=
    fun i => ⟨fun _ => ⟨γ.onSupport.degree i,rfl⟩, fun _ => Set.mem_univ _⟩
  exact (supportProjector_partition (ss) _ (γ.blocks_disjoint d) full X).symm.trans
    ((supportProjector_eq_id_iff (ss) Set.univ X).mpr (fun _ _ => Set.mem_univ _))

variable [Fintype I] (p : G →* H) (h : H) (d : I ↪ G)
    (cover : ∀ i, p (γ.degree i) = h ↔ ∃ x, γ.degree i = d x)

include cover in
/-- Coarsening replaces the projector by the sum over its fiber. -/
theorem degreeProjector_coarsen (X : C) :
    ((γ.coarsen p).degreeProjector h).app X = ∑ x, (γ.degreeProjector (d x)).app X :=
  supportProjector_partition (ss) _ (T := {i | p (γ.degree i) = h}) (γ.blocks_disjoint d) cover X

/-- The coarser part, exhibited as the actual biproduct of the finer parts. -/
def fiberPart (X : C) : SupportedPart ((γ.coarsen p).component k C h) X :=
  SupportedPart.partition (ss) _ (T := {i | p (γ.degree i) = h}) (γ.blocks_disjoint d)
    cover (fun x => γ.homogeneousPart (d x) X)

theorem fiberPart_map {X Y : C} (f : X ⟶ Y) :
    (SupportedPart.projection (γ.fiberPart p h d cover)).map f =
      biproduct.map (fun x => (SupportedPart.projection (γ.homogeneousPart (d x))).map f) :=
  SupportedPart.partition_map (ss) _ (T := {i | p (γ.degree i) = h}) (γ.blocks_disjoint d)
    cover (fun x => γ.homogeneousPart (d x)) f

variable {l : Type*} [Field l] [IsAlgClosed l]
    {D : Type*} [Category* D] [FusionCategory l D] [Fintype (SimpleClass D)]
    (δ : FusionGrading l D H) (F : C ⥤ D) [F.Additive]
    (graded : ∀ i, δ.component l D (p (γ.degree i)) (F.obj i.rep))

include cover graded in
theorem degreeProjector_image (X : C) :
    (δ.degreeProjector h).app (F.obj X) = F.map (∑ x, (γ.degreeProjector (d x)).app X) := by
  rw [← γ.degreeProjector_coarsen p h d cover]
  exact (δ.degreeProjector_map_iff (γ.coarsen p) F).mpr graded h X

/-- A graded functor for a change of groups takes the direct sum over a
fiber to the indicated part of the target, naturally in the object. -/
def fiberPartIso :
    SupportedPart.projection (γ.fiberPart p h d cover) ⋙ F ≅
      F ⋙ SupportedPart.projection (δ.homogeneousPart h) :=
  SupportedPart.projectionIso (ss) (IsMultifusionCategory.semisimple (C := D) l)
    (S := {i | p (γ.degree i) = h}) (T := {j | δ.degree j = h})
    F ((δ.degreeProjector_map_iff (γ.coarsen p) F).mpr graded h)
    (γ.fiberPart p h d cover) (δ.homogeneousPart h)

@[reassoc (attr := simp)]
theorem fiberPartIso_hom_ι (X : C) :
    (γ.fiberPartIso p h d cover δ F graded).hom.app X ≫ (δ.homogeneousPart h (F.obj X)).ι =
      F.map (biproduct.desc fun x => (γ.homogeneousPart (d x) X).ι) :=
  SupportedPart.projectionIso_hom_app_ι
    (S := {i | p (γ.degree i) = h}) (T := {j | δ.degree j = h})
    _ _ F _ (γ.fiberPart p h d cover) _ _

include cover graded in
theorem homogeneousPart_fpDim_image [F.Monoidal] (X : C) :
    fusionFPDim l (δ.homogeneousPart h (F.obj X)).obj =
      ∑ x, fusionFPDim k (γ.homogeneousPart (d x) X).obj :=
  (fusionFPDim_iso l ((γ.fiberPartIso p h d cover δ F graded).app X).symm).trans
    ((fusionFPDim_monoidal_between k l F _).trans (fusionFPDim_biproduct k (fun x =>
      (γ.homogeneousPart (d x) X).obj)))

variable {V : D ⥤ C} (a : F ⊣ V)

include graded a in
theorem degreeProjector_adjoint_coarsen (Y : D) :
    ((γ.coarsen p).degreeProjector h).app (V.obj Y) =
      V.map ((δ.degreeProjector h).app Y) :=
  (a.map_end_iff ((γ.coarsen p).degreeProjector h) (δ.degreeProjector h)).mp
    ((δ.degreeProjector_map_iff (γ.coarsen p) F).mpr graded h) Y

include cover graded a in
/-- A right adjoint takes a projection at the target to the
whole fiber of projections at the source. -/
theorem degreeProjector_adjoint (Y : D) :
    V.map ((δ.degreeProjector h).app Y) = ∑ x, (γ.degreeProjector (d x)).app (V.obj Y) := by
  rw [← γ.degreeProjector_coarsen p h d cover]
  exact (γ.degreeProjector_adjoint_coarsen p h δ F graded a Y).symm

/-- The adjoint carries each part to the sum over its entire fiber. -/
def adjointFiberPartIso :
    SupportedPart.projection (δ.homogeneousPart h) ⋙ V ≅
      V ⋙ SupportedPart.projection (γ.fiberPart p h d cover) :=
  SupportedPart.projectionIso (IsMultifusionCategory.semisimple (C := D) l) (ss)
    (T := {i | p (γ.degree i) = h}) (S := {j | δ.degree j = h})
    V (γ.degreeProjector_adjoint_coarsen p h δ F graded a)
    (δ.homogeneousPart h) (γ.fiberPart p h d cover)

@[reassoc (attr := simp)]
theorem adjointFiberPartIso_hom_ι (Y : D) :
    (γ.adjointFiberPartIso p h d cover δ F graded a).hom.app Y ≫
      biproduct.desc (fun x => (γ.homogeneousPart (d x) (V.obj Y)).ι) =
      V.map (δ.homogeneousPart h Y).ι :=
  SupportedPart.projectionIso_hom_app_ι
    (T := {i | p (γ.degree i) = h}) (S := {j | δ.degree j = h})
    _ _ V _ _ (γ.fiberPart p h d cover) _

end CatLib.FusionGrading
