/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:52:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.FusionGradings
public import CatLib.FusionCategory.Sphericalization.SelfDual
public import CatLib.FusionCategory.Center.FiniteLength
public import CatLib.FusionCategory.Center.Semisimplicity
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # Homogeneous components of a graded fusion category -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ZeroObject Classical
set_option backward.isDefEq.respectTransparency false
namespace CatLib.FusionGrading

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)

abbrev Component (g : G) := (γ.component k C g).FullSubcategory

instance (g : G) : (γ.component k C g).IsClosedUnderSubobjects where
  prop_of_mono f _ h i := fun ⟨a,ha⟩ => h i ⟨a ≫ f, by
    intro eq
    exact ha ((cancel_mono f).mp (by simpa using eq))⟩

instance (g : G) : (γ.component k C g).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ h i := fun ⟨a,ha⟩ => by
    let := FusionCategory.projective k i.rep
    exact h i ⟨Projective.factorThru a f,fun eq => ha (by rw [← Projective.factorThru_comp a f,eq,zero_comp])⟩

instance (g : G) : (γ.component k C g).ContainsZero where
  exists_zero := ⟨0,isZero_zero _,fun _ ⟨_,ha⟩ => False.elim (ha ((isZero_zero _).eq_of_tgt _ _))⟩

instance (g : G) : (γ.component k C g).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro X ⟨p⟩ i ⟨f,hf⟩
    by_contra h
    apply hf
    apply p.isLimit.hom_ext
    intro j
    rw [zero_comp]
    by_contra neq
    exact h (p.prop_diag_obj j i ⟨f ≫ p.π.app j,neq⟩)⟩

theorem component_simple_rep (g : G) (i : SimpleClass C) :
    γ.component k C g i.rep ↔ γ.degree i = g := by
  constructor
  · intro h
    exact h i ⟨𝟙 _,id_nonzero _⟩
  · rintro hi j ⟨f,hf⟩
    let := isIso_of_hom_simple hf
    have eq : j = i := by
      simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
    exact eq ▸ hi

/-- The inclusion of a homogeneous component preserves simple objects:
every subobject downstairs is supported in the same degree. -/
theorem simple_underlying {g : G} (A : γ.Component g) [Simple A] : Simple A.obj := by
  let P := γ.component k C g
  constructor
  intro Y f _
  let Y' : P.FullSubcategory := ⟨Y,P.prop_of_mono f A.property⟩
  let f' : Y' ⟶ A := P.homMk f
  let : Mono f' := P.ι.mono_of_mono_map (show Mono (P.ι.map f') from inferInstanceAs (Mono f))
  change IsIso (P.ι.map f') ↔ P.ι.map f' ≠ 0
  rw [isIso_iff_of_reflects_iso f' P.ι, ne_eq, P.ι.map_eq_zero_iff,Simple.mono_isIso_iff_nonzero]

/-- The simple classes of a component are exactly the fiber of the grading. -/
def componentSimpleEquiv (g : G) : SimpleClass (γ.Component g) ≃ {i // γ.degree i = g} := by
  let P := γ.component k C g
  let : P.ι.PreservesMonomorphisms := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let right (i : SimpleClass (γ.Component g)) : Simple i.rep.obj := simple_underlying γ i.rep
  let label (i : SimpleClass (γ.Component g)) := @SimpleClass.of C _ _ i.rep.obj (right i)
  have mem (i : SimpleClass (γ.Component g)) : γ.degree (label i) = g := by
    let := right i
    exact i.rep.property (label i) ⟨(SimpleClass.repOfIso i.rep.obj).hom,
      (isIso_iff_nonzero _).mp (by infer_instance)⟩
  apply Equiv.ofBijective (fun i => (⟨label i,mem i⟩ : {i // γ.degree i = g}))
  constructor
  · intro i j eq
    let := right i
    let := right j
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp (congrArg Subtype.val eq : label i = label j)
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨P.isoMk (X := i.rep) (Y := j.rep) e⟩
  · rintro ⟨i,hi⟩
    let I : γ.Component g := ⟨i.rep,(component_simple_rep γ g i).mpr hi⟩
    let : Simple I := @Functor.simple_of_simple_obj _ _ _ _ _ _ P.ι _ _ _ _ I
      (inferInstanceAs (Simple i.rep))
    refine ⟨SimpleClass.of I,Subtype.ext ?_⟩
    have iso := P.ι.mapIso (SimpleClass.repOfIso I)
    let := right (SimpleClass.of I)
    change label (SimpleClass.of I) = i
    have ei : (SimpleClass.of I).rep.obj ≅ i.rep := iso
    exact (SimpleClass.of_eq_iff.mpr ⟨ei⟩).trans (SimpleClass.of_rep i)

theorem degree_unit : γ.degree (fusionUnitClass k) = 1 := by
  let B := fusionBasedRingData (C := C) k
  let u := fusionUnitClass (C := C) k
  have nz : B.coeff u u u ≠ 0 := by
    change (fusionClassBasis k).repr ((fusionClassBasis k) u * (fusionClassBasis k) u) u ≠ 0
    rw [show (fusionClassBasis k) u * (fusionClassBasis k) u = (fusionClassBasis k) u by rw [fusionClassBasis_unit k,one_mul]]
    simp
  have h := γ.mul_degree u u u nz
  exact mul_left_cancel (show γ.degree u * γ.degree u = γ.degree u * 1 by simpa using h.symm)

/-- Tensoring objects supported in degrees `g` and `h` gives an object in degree `g * h`. -/
theorem tensor_support {X Y : C} {g h : G} (hx : γ.component k C g X) (hy : γ.component k C h Y) :
    γ.component k C (g*h) (X ⊗ Y) := by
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
  have nz : (fusionPositiveBasis (C := C) k).coeff l j i ≠ 0 := by
    change (fusionClassBasis k).repr ((fusionClassBasis k) l * (fusionClassBasis k) j) i ≠ 0
    rw [fusionClassBasis_mul_coeff]
    exact_mod_cast ij.ne'
  rw [γ.mul_degree l j i nz, hx l (Module.finrank_pos_iff_exists_ne_zero.mp lx),
    hy j (Module.finrank_pos_iff_exists_ne_zero.mp jy)]

instance : (γ.component k C 1).IsMonoidal where
  prop_unit := (γ.component k C 1).prop_of_iso (fusionUnitClassRepIso k)
    ((component_simple_rep γ _ _).mpr (degree_unit γ))
  prop_tensor _ _ hx hy := by simpa using tensor_support γ hx hy

private theorem degree_of_map_to_unit {g : G} {Z : C} (hz : γ.component k C g Z)
    (f : Z ⟶ 𝟙_ C) (hf : f ≠ 0) : g = 1 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let := epi_of_nonzero_to_simple hf
  have hu := (γ.component k C g).prop_of_epi f hz
  have hr := (γ.component k C g).prop_of_iso (fusionUnitClassRepIso k).symm hu
  exact ((component_simple_rep γ _ _).mp hr).symm.trans (degree_unit γ)

/-- Right duality carries `C_g` to `C_{g⁻¹}`, since the evaluation
`Xᘁ ⊗ X ⟶ 𝟙` pairs only inverse degrees. -/
theorem rightDual_support {X : C} {g : G} (hx : γ.component k C g X) :
    γ.component k C g⁻¹ (Xᘁ : C) := by
  rintro i ⟨f,hf⟩
  let E := tensorRightHomLinearEquiv k i.rep X (Xᘁ : C) (𝟙_ C)
  let a := E.symm (f ≫ (λ_ (Xᘁ : C)).inv)
  have nz : a ≠ 0 := by
    intro ha
    have h := congrArg E ha
    simp [a] at h
    exact hf h
  exact eq_inv_of_mul_eq_one_left <| degree_of_map_to_unit γ (tensor_support γ
    ((component_simple_rep γ _ i).mpr rfl) hx) a nz

/-- Left duality carries `C_g` to `C_{g⁻¹}` using the pairing
`X ⊗ ᘁX ⟶ 𝟙`. -/
theorem leftDual_support {X : C} {g : G} (hx : γ.component k C g X) :
    γ.component k C g⁻¹ (ᘁX : C) := by
  rintro i ⟨f,hf⟩
  let E := tensorLeftHomLinearEquiv k i.rep (ᘁX : C) X (𝟙_ C)
  let a := E.symm (f ≫ (ρ_ (ᘁX : C)).inv)
  have nz : a ≠ 0 := by
    intro ha
    have h := congrArg E ha
    simp [a] at h
    exact hf h
  exact eq_inv_of_mul_eq_one_right <| degree_of_map_to_unit γ (tensor_support γ hx
    ((component_simple_rep γ _ i).mpr rfl)) a nz

theorem neutral_rightDual {X : C} (hx : γ.component k C 1 X) : γ.component k C 1 (Xᘁ : C) := by
  simpa using γ.rightDual_support hx

theorem neutral_leftDual {X : C} (hx : γ.component k C 1 X) : γ.component k C 1 (ᘁX : C) := by
  simpa using γ.leftDual_support hx

/-- The internal Hom object `m'ᘁ ⊗ m` of two objects of degree `g` is neutral. -/
theorem neutral_rightDual_tensor {g : G} (m' m : γ.Component g) :
    γ.component k C 1 (m'.objᘁ ⊗ m.obj) := by
  simpa using γ.tensor_support (γ.rightDual_support m'.property) m.property

/-- The product `m ⊗ m'ᘁ` of homogeneous objects of the same degree is neutral. -/
theorem neutral_tensor_rightDual {g : G} (m m' : γ.Component g) :
    γ.component k C 1 (m.obj ⊗ m'.objᘁ) := by
  simpa using γ.tensor_support m.property (γ.rightDual_support m'.property)

instance : RigidCategory (γ.Component 1) where
  rightDual X := {
    rightDual := ⟨X.objᘁ, neutral_rightDual γ X.property⟩
    exact := @ExactPairing.ofFullyFaithful _ _ _ _ _ _ (γ.component k C 1).ι _ _ _
      X ⟨X.objᘁ, neutral_rightDual γ X.property⟩ (RightRigidCategory.rightDual X.obj).exact }
  leftDual X := {
    leftDual := ⟨ᘁX.obj, neutral_leftDual γ X.property⟩
    exact := @ExactPairing.ofFullyFaithful _ _ _ _ _ _ (γ.component k C 1).ι _ _ _
      ⟨ᘁX.obj, neutral_leftDual γ X.property⟩ X (LeftRigidCategory.leftDual X.obj).exact }

instance : MonoidalPreadditive (γ.Component 1) :=
  monoidalPreadditive_of_faithful (γ.component k C 1).ι

private theorem component_injective {g : G} (X : γ.Component g) : Injective X := by
  let F := (γ.component k C g).ι
  let : F.PreservesMonomorphisms := (γ.component k C g).preservesMonomorphisms_ι_of_isNormalEpiCategory
  let := FusionCategory.projective k X.obj
  let : Injective (F.obj X) := injective_of_projective X.obj
  constructor
  intro Y Z a b _
  refine ⟨F.preimage (Injective.factorThru (F.map a) (F.map b)), F.map_injective ?_⟩
  simp [Injective.comp_factorThru]

/-- The inclusion of every homogeneous component preserves finite limits and colimits. -/
theorem componentExact (g : G) : PreservesFiniteLimits (γ.component k C g).ι ∧
    PreservesFiniteColimits (γ.component k C g).ι := by
  let F := (γ.component k C g).ι
  apply ((Functor.exact_tfae F).out 1 4).mp
  intro S hs
  let := component_injective γ S.X₁
  exact (hs.splittingOfInjective.map F).shortExact

/-- The fiber label of a simple in the component is the class of its underlying object. -/
theorem componentSimpleEquiv_val (g : G) (i : SimpleClass (γ.Component g)) :
    (componentSimpleEquiv γ g i).val = @SimpleClass.of C _ _ i.rep.obj (simple_underlying γ i.rep) := rfl

/-- The degree-one subcategory of a graded fusion category is a fusion
category, with tensor products and duals inherited from the ambient category. -/
instance neutralFusion : IsFusionCategory k (γ.Component 1) := by
  let P := γ.component k C 1
  let F := P.ι
  have exact := componentExact γ 1
  let : PreservesFiniteLimits F := exact.1
  let : PreservesFiniteColimits F := exact.2
  let : LocallyFinite k (γ.Component 1) := {
    finite_length := FusionCenter.finiteLength_of_faithful_exact k F
    hom_finite X Y := FiniteDimensional.of_injective (F.mapLinearMap k) F.map_injective }
  let : MonoidalLinear k (γ.Component 1) := MonoidalLinear.ofFaithful k F
  let : IsMultitensorCategory k (γ.Component 1) := {}
  let : Finite (SimpleClass (γ.Component 1)) := Finite.of_equiv _ (componentSimpleEquiv γ 1).symm
  apply IsFusionCategory.ofSemisimple k _ (fun X =>
    FusionCenter.semisimple_of_injectives (component_injective γ) (LocallyFinite.finite_length (k := k) X))
  let U := 𝟙_ (γ.Component 1)
  have scalar (r : k) : ((algebraMap k (End U) r).asHom).hom = (algebraMap k (End (𝟙_ C)) r).asHom := rfl
  obtain ⟨inj,sur⟩ := IsTensorCategory.unit_scalars (k := k) (C := C)
  refine ⟨fun r s e => inj (End.ext ((scalar r).symm.trans ((congrArg (fun z : End U => z.asHom.hom) e).trans (scalar s)))), ?_⟩
  intro f
  obtain ⟨r,hr⟩ := sur (End.of f.asHom.hom)
  exact ⟨r,End.ext (ObjectProperty.hom_ext _ ((scalar r).trans (congrArg End.asHom hr)))⟩


/-- The neutral component as a fusion category, with the restricted tensor product. -/
@[instance_reducible] def neutralFusionCategory : FusionCategory k (γ.Component 1) :=
  FusionCategory.ofExisting k (γ.Component 1)

end CatLib.FusionGrading

