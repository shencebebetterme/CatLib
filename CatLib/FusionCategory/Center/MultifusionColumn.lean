/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:16:23 +08:00
-/
module

public import CatLib.FusionCategory.Center.Fusion
public import CatLib.TensorCategory.Module.BlockMorita
public import CatLib.TensorCategory.Module.ExactCenter
public import CatLib.CategoryTheory.Monoidal.CenterOpposite

/-! # Centers of indecomposable multifusion categories

The module category of a single column identifies the center with the
center of the corresponding diagonal fusion block. This permits a
decomposable tensor unit in the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits MonoidalOpposite BlockMorita
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k]
  {C : Type*} [Category* C] [MultifusionCategory k C]

include k in
/-- Every arrow in a semisimple abelian category admits an inner inverse.
After a fully faithful embedding, this still splits every monomorphism
between the embedded objects. -/
private theorem innerInverse {X Y : C} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  let p := factorThruImage f
  let i := image.ι f
  let U := image f
  let : Projective U := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) U
  let : Injective U := injective_of_projective U
  let s := Projective.factorThru (𝟙 U) p
  let r := Injective.factorThru (𝟙 U) i
  have ps : s ≫ p = 𝟙 U := Projective.factorThru_comp ..
  have ir : i ≫ r = 𝟙 U := Injective.comp_factorThru ..
  have fac : p ≫ i = f := image.fac f
  refine ⟨r ≫ s, ?_⟩
  conv_lhs => rw [← fac]
  simp only [Category.assoc, reassoc_of% ir, reassoc_of% ps]
  exact (p ≫= Category.id_comp i).trans fac

variable (k) in
include k in
/-- A full subcategory of a finite semisimple category inherits the
splitting of all its monomorphisms, without a closure condition on images. -/
theorem injective_of_fullyFaithful_to_multifusion {B : Type*} [Category* B]
    (F : B ⥤ C) [F.Full] [F.Faithful] (X : B) : Injective X := by
  constructor
  intro W V f i hi
  obtain ⟨g, hg⟩ := innerInverse (k := k) (F.map i)
  let t := F.preimage g
  have h : i ≫ t ≫ i = i := F.map_injective (by simpa [t, Functor.map_comp] using hg)
  have ti : i ≫ t = 𝟙 W := (cancel_mono i).mp (by simpa only [Category.assoc, Category.id_comp] using h)
  exact ⟨t ≫ f, by rw [← Category.assoc, ti, Category.id_comp]⟩

variable (k) [IsAlgClosed k] {U : C} [Simple U] (u : Retract U (𝟙_ C))
local notation "D" => DualModuleCategory C (Column u) k

/-- The semisimple diagonal block supplies a fusion structure on the
reverse dual of a column of any multifusion category. -/
@[instance_reducible] def columnDualFusion : FusionCategory k (D)ᴹᵒᵖ := by
  letI := columnLinear k u
  letI := diagonalTensor k u
  letI := (diagonalTensor k u).rigid
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := (D)ᴹᵒᵖ)
  let F := (diagonalEquivalence k u).inverse ⋙ (block u u).ι
  have inj := injective_of_fullyFaithful_to_multifusion k F
  letI : IsFusionCategory k (D)ᴹᵒᵖ := IsFusionCategory.ofSemisimple k _
    (fun X => semisimple_of_injectives inj (LocallyFinite.finite_length (k := k) X))
    (IsTensorCategory.unit_scalars (k := k))
  exact FusionCategory.ofExisting k _

include u in
/-- The center of an indecomposable multifusion category has only injective
objects in characteristic zero. A single column detects the central action. -/
theorem injective_of_column [CharZero k] (hc : IsIndecomposableMultitensorCategory C)
    (Z : Center C) : Injective Z := by
  let := columnLinear k u
  let := columnDualFusion k u
  let := (columnDualFusion k u).rigid
  let := FusionCategory.center k ((D)ᴹᵒᵖ)
  let (X : C) : PreservesFiniteColimits (MonoidalLeftAction.actionLeft (Column u) X) := (actionLeft_exact X).2
  let (m : Column u) : (MonoidalLeftAction.actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let h := column_faithful k u hc
  let := DualModuleCategory.centerActionIsEquivalenceOfFaithful k h
  let F := DualModuleCategory.centerAction C (Column u) k ⋙ CenterOpposite.functor (D)
  exact injective_of_fullyFaithful_to_multifusion k F Z

/-- A decomposition of the tensor unit, or a choice of one of its simple
summands, is unnecessary in the splitting statement. -/
theorem injective_of_indecomposable [CharZero k] (hc : IsIndecomposableMultitensorCategory C)
    (Z : Center C) : Injective Z := by
  by_cases zero : IsZero (𝟙_ C)
  · have z (Y : C) : IsZero Y := ((tensorRight Y).map_isZero zero).of_iso (λ_ Y).symm
    constructor
    intro W V f i _
    exact ⟨0, Center.ext _ _ ((z W.1).eq_of_src _ _)⟩
  · obtain ⟨A, hA, i, hi⟩ := (LocallyFinite.finite_length (k := k) (𝟙_ C)).exists_simple_mono zero
    let : Projective A := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) A
    let : Injective A := injective_of_projective A
    let a : Retract A (𝟙_ C) := ⟨i, Injective.factorThru (𝟙 _) i, Injective.comp_factorThru ..⟩
    exact injective_of_column k a hc Z

/-- In particular the central adjunction unit splits for every object of
the center and any choice of the right adjoint. -/
theorem inductionUnit_split_of_indecomposable [CharZero k] (hc : IsIndecomposableMultitensorCategory C)
    {I : C ⥤ Center C} (a : Center.forget C ⊣ I) (Z : Center C) :
    IsSplitMono (a.unit.app Z) := by
  let : Injective Z := injective_of_indecomposable k hc Z
  let : Injective ((𝟭 (Center C)).obj Z) := (inferInstance : Injective Z)
  change IsSplitMono (a.unit.app Z : Z ⟶ I.obj Z.1)
  exact IsSplitMono.mk' ⟨Injective.factorThru (𝟙 Z) _, Injective.comp_factorThru ..⟩

end CatLib.FusionCenter
