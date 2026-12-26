/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:16:43 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Fusion
public import CatLib.FusionCategory.Grading.PrimeCentralRepresentation
public import CatLib.FusionCategory.Symmetric.CondensationInduction
public import CatLib.TensorCategory.Tannaka.DeligneClassification
public import CatLib.TensorCategory.Center.EndHalfBraiding

/-! # The fiber functor of a central copy of Rep(G) supported on the unit

The half-braiding on two sums of units flips their vector labels.
Thus taking maps from the unit on the image is a symmetric fiber
functor. EGNO 9.9.22 identifies it with the usual forgetful functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralFiber
open CategoryTheory MonoidalCategory Limits FusionCenter UnitHom.Small Tannaka
open Functor.LaxMonoidal FiniteGroupRepresentations
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u

variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] {C : Type*} [Category* C] [FusionCategory k C]
    (F : FDRep k G ⥤ Center C) [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
    (sums : ∀ V, IsSumOfTensorUnits (F.obj V).1)

local notation "U" => 𝟙_ C
local notation "T" => F ⋙ Center.forget C
local notation "H" => UnitHom.Small.functor (C := C) k

abbrev fiber := (T) ⋙ (H)

omit [IsAlgClosed k] in
theorem unit_flip (Z W : Center C) (a : (U) ⟶ Z.1) (b : (U) ⟶ W.1) :
    (λ_ (U)).inv ≫ (a ⊗ₘ b) ≫ (Z.2.β W.1).hom = (λ_ (U)).inv ≫ (b ⊗ₘ a) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, Z.2.naturality, HalfBraiding.β_unit_hom,
    Category.assoc, rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc,
    leftUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def']

@[instance_reducible] def braided : (fiber F).Braided := by
  let : IsIso (ε (H)) := isIso_unitMap k (IsTensorCategory.unit_scalars (C := C) (k := k))
  let : IsIso (ε (fiber F)) := by
    change IsIso (ε (H) ≫ (H).map (ε (T)))
    infer_instance
  let (V W : FDRep k G) : IsIso (μ (fiber F) V W) := by
    let : IsIso (μ (H) ((T).obj V) ((T).obj W)) :=
      isIso_tensorator_of_sumOfUnits _ (sums V) _
    change IsIso (μ (H) ((T).obj V) ((T).obj W) ≫ (H).map (μ (T) V W))
    infer_instance
  refine { toMonoidal := Functor.Monoidal.ofLaxMonoidal (fiber F), braided := ?_ }
  intro V W
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro p q
  obtain ⟨a,rfl⟩ := (coord k (F.obj V).1).surjective p
  obtain ⟨b,rfl⟩ := (coord k (F.obj W).1).surjective q
  change (H).map ((F.map (β_ V W).hom).f)
      ((H).map (μ (T) V W) (tensorator k _ _ (coord k _ a ⊗ₜ[k] coord k _ b))) =
    (H).map (μ (T) W V) (tensorator k _ _ (coord k _ b ⊗ₜ[k] coord k _ a))
  have eq := congrArg Center.Hom.f (Functor.LaxBraided.braided (F := F) V W)
  change (μ F V W).f ≫ (F.map (β_ V W).hom).f =
    ((F.obj V).2.β (F.obj W).1).hom ≫ (μ F W V).f at eq
  have comp (V W) : μ (T) V W = (μ F V W).f := Category.id_comp _
  rw [comp, comp, tensorator_coord, tensorator_coord, map_coord, map_coord]
  erw [map_coord, Category.assoc,
    eq, ← Category.assoc _ _ (μ F W V).f, Category.assoc _ _ ((F.obj V).2.β _).hom, unit_flip]
  rfl

omit [IsAlgClosed k] [F.Braided] in
include sums in
theorem isFiber : IsFiberFunctorBase k (fiber F) := by
  let (V : FDRep k G) : Projective V :=
    projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) V
  have ex := exact_of_all_projective (fiber F)
  refine ⟨⟨?_⟩, inferInstance, ex.1, ex.2, fun X => UnitHom.Small.finite k _⟩
  intro V W f g e
  apply (T).map_injective
  have point (p : (U) ⟶ (T).obj V) : p ≫ (T).map f = p ≫ (T).map g := by
    apply (coord k _).injective
    rw [← map_coord, ← map_coord]
    exact ConcreteCategory.congr_hom e _
  obtain ⟨n,⟨a⟩⟩ := sums V
  apply (cancel_epi a.inv).mp
  apply biproduct.hom_ext'
  intro j
  exact (Category.assoc _ _ _).symm.trans ((point _).trans (Category.assoc _ _ _))

include sums in
theorem exists_identification :
    ∃ e : underlying (𝟭 (FDRep k G)) ≅ fiber F, e.hom.IsMonoidal := by
  let := braided F sums
  let L := underlying (𝟭 (FDRep k G))
  let (V : FDRep k G) : Projective V :=
    projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) V
  have ex := exact_of_all_projective L
  have hf : IsFiberFunctorBase k L :=
    ⟨inferInstance,inferInstance,ex.1,ex.2,fun V => inferInstanceAs (FiniteDimensional k V)⟩
  obtain ⟨e, he⟩ := exists_monoidalIso_of_braided hf (isFiber F sums)
  refine ⟨e, ?_⟩
  exact he

/-- The identification of the vector labels with columns of the unit is
natural, multiplicative and normalized. -/
structure Frame where
  col (V : FDRep k G) : V ≃ₗ[k] ((U) ⟶ (F.obj V).1)
  natural {V W : FDRep k G} (f : V ⟶ W) (v : V) :
    col W (f.hom v) = col V v ≫ (F.map f).f
  tensor (V W : FDRep k G) (v : V) (w : W) :
    col (V ⊗ W) (v ⊗ₜ[k] w) = (λ_ (U)).inv ≫ (col V v ⊗ₘ col W w) ≫ (μ F V W).f
  unit : col (𝟙_ (FDRep k G)) (1 : k) = (ε F).f

include sums in
theorem exists_frame : Nonempty (Frame F) := by
  obtain ⟨e, he⟩ := exists_identification F sums
  let c (V : FDRep k G) : V ≃ₗ[k] ((U) ⟶ (F.obj V).1) :=
    (e.app V).toLinearEquiv.trans (coord k _).symm
  have ec (V : FDRep k G) (v : V) :
      e.hom.app V v = coord k _ (c V v) := ((coord k _).apply_symm_apply _).symm
  refine ⟨⟨c, ?_, ?_, ?_⟩⟩
  · intro V W f v
    apply (coord k _).injective
    rw [← ec, ← map_coord, ← ec]
    exact ConcreteCategory.congr_hom (e.hom.naturality f) v
  · intro V W v w
    apply (coord k _).injective
    rw [← ec]
    have h := ConcreteCategory.congr_hom (he.tensor V W) (v ⊗ₜ[k] w)
    change e.hom.app (V ⊗ W) (v ⊗ₜ[k] w) =
      (H).map (μ (T) V W) (tensorator k _ _ (e.hom.app V v ⊗ₜ[k] e.hom.app W w)) at h
    have comp : μ (T) V W = (μ F V W).f := Category.id_comp _
    rw [h, comp, ec V, ec W]
    change (H).map (μ F V W).f (tensorator k (F.obj V).1 (F.obj W).1
      (coord k _ (c V v) ⊗ₜ[k] coord k _ (c W w))) = _
    rw [tensorator_coord, ← Category.assoc]
    exact map_coord k (μ F V W).f _
  · apply (coord k _).injective
    rw [← ec]
    have h := ConcreteCategory.congr_hom he.unit (1 : k)
    change e.hom.app (𝟙_ (FDRep k G)) (1 : k) = (H).map (ε (T)) (unitMap k 1) at h
    have comp : ε (T) = (ε F).f := Category.id_comp _
    rw [h, comp, unitMap_apply, one_smul, map_coord, Category.id_comp]
    rfl

end CatLib.CentralFiber
