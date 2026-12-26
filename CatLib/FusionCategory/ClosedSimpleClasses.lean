/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:39:23 +08:00
-/
module

public import CatLib.FusionCategory.GradedComponents

/-! # Fusion subcategories on closed sets of simple classes -/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ZeroObject Classical
set_option backward.isDefEq.respectTransparency false
namespace CatLib

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

/-- A collection of simple classes closed under the operations generating
a fusion subcategory: the unit, duals, and all constituents of products. -/
structure ClosedSimpleClasses where
  mem : SimpleClass C → Prop
  unit : mem (fusionUnitClass k)
  dual : ∀ i, mem i → mem (fusionDualClass k i)
  mul : ∀ i j l, mem i → mem j → fusionMultiplicity k i.rep j.rep l.rep ≠ 0 → mem l

namespace ClosedSimpleClasses
open CatLib.FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k C} (S : ClosedSimpleClasses k C)
def property : ObjectProperty C :=
  fun X => ∀ i : SimpleClass C, (∃ f : i.rep ⟶ X, f ≠ 0) → S.mem i
abbrev Category := S.property.FullSubcategory

/-- The simple labels of S, represented in the ambient category. -/
abbrev Label := {i : SimpleClass C // S.mem i}

instance : S.property.IsClosedUnderSubobjects where
  prop_of_mono f _ h i := fun ⟨a,ha⟩ => h i ⟨a ≫ f, by
    intro eq
    exact ha ((cancel_mono f).mp (by simpa using eq))⟩

instance : S.property.IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ h i := fun ⟨a,ha⟩ => by
    let := FusionCategory.projective k i.rep
    exact h i ⟨Projective.factorThru a f,fun eq => ha (by rw [← Projective.factorThru_comp a f,eq,zero_comp])⟩

instance : S.property.ContainsZero where
  exists_zero := ⟨0,isZero_zero _,fun _ ⟨_,ha⟩ => False.elim (ha ((isZero_zero _).eq_of_tgt _ _))⟩

instance : S.property.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro X ⟨p⟩ i ⟨f,hf⟩
    by_contra h
    apply hf
    apply p.isLimit.hom_ext
    intro j
    rw [zero_comp]
    by_contra neq
    exact h (p.prop_diag_obj j i ⟨f ≫ p.π.app j,neq⟩)⟩

theorem simple_rep (i : SimpleClass C) :
    S.property i.rep ↔ S.mem i := by
  constructor
  · intro h
    exact h i ⟨𝟙 _,id_nonzero _⟩
  · rintro hi j ⟨f,hf⟩
    let := isIso_of_hom_simple hf
    have eq : j = i := by
      simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
    exact eq ▸ hi

/-- The inclusion of the supported subcategory preserves simple objects:
every subobject downstairs is supported in the same degree. -/
theorem simple_underlying (A : S.Category) [Simple A] : Simple A.obj := by
  let P := S.property
  constructor
  intro Y f _
  let Y' : P.FullSubcategory := ⟨Y,P.prop_of_mono f A.property⟩
  let f' : Y' ⟶ A := P.homMk f
  let : Mono f' := P.ι.mono_of_mono_map (show Mono (P.ι.map f') from inferInstanceAs (Mono f))
  change IsIso (P.ι.map f') ↔ P.ι.map f' ≠ 0
  rw [isIso_iff_of_reflects_iso f' P.ι, ne_eq, P.ι.map_eq_zero_iff,Simple.mono_isIso_iff_nonzero]

/-- The simple classes are exactly the specified subset of ambient labels. -/
def simpleEquiv : SimpleClass (S.Category) ≃ S.Label := by
  let P := S.property
  let : P.ι.PreservesMonomorphisms := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let right (i : SimpleClass (S.Category)) : Simple i.rep.obj := simple_underlying S i.rep
  let label (i : SimpleClass (S.Category)) := @SimpleClass.of C _ _ i.rep.obj (right i)
  have mem (i : SimpleClass (S.Category)) : S.mem (label i) := by
    let := right i
    exact i.rep.property (label i) ⟨(SimpleClass.repOfIso i.rep.obj).hom,
      (isIso_iff_nonzero _).mp (by infer_instance)⟩
  apply Equiv.ofBijective (fun i => (⟨label i,mem i⟩ : {i // S.mem i}))
  constructor
  · intro i j eq
    let := right i
    let := right j
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp (congrArg Subtype.val eq : label i = label j)
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨P.isoMk (X := i.rep) (Y := j.rep) e⟩
  · rintro ⟨i,hi⟩
    let I : S.Category := ⟨i.rep,(simple_rep S i).mpr hi⟩
    let : Simple I := @Functor.simple_of_simple_obj _ _ _ _ _ _ P.ι _ _ _ _ I
      (inferInstanceAs (Simple i.rep))
    refine ⟨SimpleClass.of I,Subtype.ext ?_⟩
    have iso := P.ι.mapIso (SimpleClass.repOfIso I)
    let := right (SimpleClass.of I)
    change label (SimpleClass.of I) = i
    have ei : (SimpleClass.of I).rep.obj ≅ i.rep := iso
    exact (SimpleClass.of_eq_iff.mpr ⟨ei⟩).trans (SimpleClass.of_rep i)


variable [Fintype (SimpleClass C)]

private theorem tensor_support {X Y : C} (hx : S.property X) (hy : S.property Y) :
    S.property (X ⊗ Y) := by
  rintro i ⟨f,hf⟩
  have p := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr ⟨f,hf⟩
  change 0 < Module.finrank k (i.rep ⟶ (tensorLeft X).obj Y) at p
  rw [hom_finrank_map_eq_sum_simples k] at p
  obtain ⟨j,_,pj⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp p
  have jy := Nat.pos_of_mul_pos_right pj
  have tj := Nat.pos_of_mul_pos_left pj
  change 0 < Module.finrank k (i.rep ⟶ (tensorRight j.rep).obj X) at tj
  rw [hom_finrank_map_eq_sum_simples k] at tj
  obtain ⟨l,_,pl⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp tj
  have lx := Nat.pos_of_mul_pos_right pl
  have ij := Nat.pos_of_mul_pos_left pl
  exact S.mul l j i (hx l (Module.finrank_pos_iff_exists_ne_zero.mp lx))
    (hy j (Module.finrank_pos_iff_exists_ne_zero.mp jy)) ij.ne'

instance : S.property.IsMonoidal where
  prop_unit := S.property.prop_of_iso (fusionUnitClassRepIso k) ((simple_rep S _).mpr S.unit)
  prop_tensor _ _ := tensor_support S

omit [Fintype (SimpleClass C)] in
theorem rightDual_mem {X : C} (hx : S.property X) : S.property (Xᘁ : C) := by
  obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition k X
  let V (i : Fin n) := (v i).rep
  have hv (i : Fin n) : S.mem (v i) := hx (v i) ⟨biproduct.ι V i ≫ e.inv, by
    intro hz
    have z : biproduct.ι V i=0 := (cancel_mono e.inv).mp (by simpa using hz)
    have h := biproduct.ι_π_self V i
    rw [z,zero_comp] at h
    exact id_nonzero _ h.symm⟩
  have hd (i : Fin n) : S.property ((V i)ᘁ : C) := by
    let := simple_rightDual k (V i)
    exact S.property.prop_of_iso (SimpleClass.repOfIso ((V i)ᘁ : C)) ((simple_rep S _).mpr (S.dual _ (hv i)))
  apply S.property.prop_of_iso ((rightDualBiproductIso V).symm ≪≫ dualIso e)
  rintro i ⟨f,hf⟩
  by_contra hn
  apply hf
  apply biproduct.hom_ext
  intro j
  rw [zero_comp]
  by_contra nz
  exact hn (hd j i ⟨_,nz⟩)

omit [Fintype (SimpleClass C)] in
theorem leftDual_mem {X : C} (hx : S.property X) : S.property (ᘁX : C) := by
  obtain ⟨eq⟩ := semisimple_leftDual_iso_rightDual k (fun Y => IsMultifusionCategory.semisimple (k := k) Y) X
  exact S.property.prop_of_iso eq.symm (rightDual_mem S hx)

instance : RigidCategory (S.Category) where
  rightDual X := {
    rightDual := ⟨X.objᘁ, rightDual_mem S X.property⟩
    exact := @ExactPairing.ofFullyFaithful _ _ _ _ _ _ S.property.ι _ _ _
      X ⟨X.objᘁ, rightDual_mem S X.property⟩ (RightRigidCategory.rightDual X.obj).exact }
  leftDual X := {
    leftDual := ⟨ᘁX.obj, leftDual_mem S X.property⟩
    exact := @ExactPairing.ofFullyFaithful _ _ _ _ _ _ S.property.ι _ _ _
      ⟨ᘁX.obj, leftDual_mem S X.property⟩ X (LeftRigidCategory.leftDual X.obj).exact }

instance : MonoidalPreadditive (S.Category) :=
  monoidalPreadditive_of_faithful S.property.ι


omit [Fintype (SimpleClass C)] in
private theorem supported_injective (X : S.Category) : Injective X := by
  let F := S.property.ι
  let : F.PreservesMonomorphisms := S.property.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let := FusionCategory.projective k X.obj
  let : Injective (F.obj X) := injective_of_projective X.obj
  constructor
  intro Y Z a b _
  refine ⟨F.preimage (Injective.factorThru (F.map a) (F.map b)), F.map_injective ?_⟩
  simp [Injective.comp_factorThru]

omit [Fintype (SimpleClass C)] in
/-- The inclusion of the supported objects preserves finite limits and colimits. -/
theorem exactInclusion : PreservesFiniteLimits S.property.ι ∧
    PreservesFiniteColimits S.property.ι := by
  let F := S.property.ι
  apply ((Functor.exact_tfae F).out 1 4).mp
  intro T hs
  let := supported_injective S T.X₁
  exact (hs.splittingOfInjective.map F).shortExact

omit [Fintype (SimpleClass C)] in
/-- The label of a simple is the class of its underlying object. -/
theorem simpleEquiv_val (i : SimpleClass (S.Category)) :
    (simpleEquiv S i).val = @SimpleClass.of C _ _ i.rep.obj (simple_underlying S i.rep) := rfl

/-- The full subcategory supported on the specified labels is a fusion category. -/
instance fusion : IsFusionCategory k (S.Category) := by
  let P := S.property
  let F := P.ι
  have exact := exactInclusion S
  let : PreservesFiniteLimits F := exact.1
  let : PreservesFiniteColimits F := exact.2
  let : LocallyFinite k (S.Category) := {
    finite_length := FusionCenter.finiteLength_of_faithful_exact k F
    hom_finite X Y := FiniteDimensional.of_injective (F.mapLinearMap k) F.map_injective }
  let : MonoidalLinear k (S.Category) := MonoidalLinear.ofFaithful k F
  let : IsMultitensorCategory k (S.Category) := {}
  let : Finite (SimpleClass (S.Category)) := Finite.of_equiv _ (simpleEquiv S).symm
  apply IsFusionCategory.ofSemisimple k _ (fun X =>
    FusionCenter.semisimple_of_injectives (supported_injective S) (LocallyFinite.finite_length (k := k) X))
  let U := 𝟙_ (S.Category)
  have scalar (r : k) : ((algebraMap k (End U) r).asHom).hom = (algebraMap k (End (𝟙_ C)) r).asHom := rfl
  obtain ⟨inj,sur⟩ := IsTensorCategory.unit_scalars (k := k) (C := C)
  refine ⟨fun r s e => inj (End.ext ((scalar r).symm.trans ((congrArg (fun z : End U => z.asHom.hom) e).trans (scalar s)))), ?_⟩
  intro f
  obtain ⟨r,hr⟩ := sur (End.of f.asHom.hom)
  exact ⟨r,End.ext (ObjectProperty.hom_ext _ ((scalar r).trans (congrArg End.asHom hr)))⟩



/-- The fusion category of objects supported on the closed set of simple labels,
with tensor product and duals inherited from the ambient category. -/
@[instance_reducible] def fusionCategory : FusionCategory k S.Category :=
  FusionCategory.ofExisting k S.Category

/-- The ambient representative of a subcategory label represents its underlying object. -/
def underlyingRepIso (i : SimpleClass S.Category) :
    (S.simpleEquiv i).1.rep ≅ i.rep.obj := by
  let := S.simple_underlying i.rep
  exact SimpleClass.repOfIso i.rep.obj

/-- The label inclusion sends the tensor unit to the ambient unit. -/
theorem unit_label : (S.simpleEquiv (fusionUnitClass k)).1 = fusionUnitClass k := by
  let := S.simple_underlying (fusionUnitClass (C := S.Category) k).rep
  let := FusionCategory.simpleUnit (C := C) k
  exact SimpleClass.of_eq_iff.mpr ⟨S.property.ι.mapIso (fusionUnitClassRepIso k)⟩

/-- Fusion multiplicities restrict to the subcategory. -/
theorem multiplicity (i j l : SimpleClass S.Category) :
    fusionMultiplicity k i.rep j.rep l.rep =
    fusionMultiplicity k (S.simpleEquiv i).1.rep (S.simpleEquiv j).1.rep (S.simpleEquiv l).1.rep := by
  let F := S.property.ι
  let t : (l.rep ⟶ i.rep ⊗ j.rep) ≃ₗ[k] (F.obj l.rep ⟶ F.obj (i.rep ⊗ j.rep)) :=
    LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective,F.map_surjective⟩
  exact t.finrank_eq.trans (fusionMultiplicity_congr k (S.underlyingRepIso i).symm
    (S.underlyingRepIso j).symm (S.underlyingRepIso l).symm)

end ClosedSimpleClasses
end CatLib
