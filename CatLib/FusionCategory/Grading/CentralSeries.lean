module

public import CatLib.FusionCategory.Grading.Adjoint
public import CatLib.FusionRing.Grading.Neutral

/-! # Universal degrees and the upper central series

The universal grading is faithful, every grading factors uniquely through it,
and the neutral component is `C_ad`. More generally, the categorical and
based-ring versions of `C⁽ⁿ⁾` agree at every step, including the terminal
subcategory of sums of the unit.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) k

/-- Every grading factors through the same homomorphism on all simple degrees. -/
theorem fusionUniversalGrading_lift {G : Type*} [Group G] (γ : FusionGrading k C G) :
    ∃! f : fusionUniversalGradingGroup k C →* G, ∀ i,
      f ((fusionUniversalGrading k C).degree i) = γ.degree i :=
  ⟨γ.lift _, γ.lift_degree _, γ.lift_unique _⟩

/-- The universal group is finite because every degree occurs on a simple. -/
theorem fusionUniversalGradingGroup_finite : Finite (fusionUniversalGradingGroup k C) :=
  Finite.of_surjective _ (fusionUniversalGrading_faithful k C)

/-- The upper central series in `C` is supported on that of `K₀(C)`. -/
theorem tensorUpperCentral_support (n : ℕ) :
    tensorUpperCentral (C := C) n = simpleSupport ((B).upperCentralSeries n) := by
  induction n with
  | zero =>
    funext X
    exact propext ⟨fun _ _ _ => Set.mem_univ _, fun _ => trivial⟩
  | succ n ih =>
    rw [tensorUpperCentral, ih, adjointSubcategory_support k]
    rfl

/-- The full neutral component consists of the objects generated under
sums, subquotients, duals and tensor products by the simple `X ⊗ Xᘁ`. -/
theorem fusionUniversalGrading_neutral :
    (fusionUniversalGrading k C).component k C 1 = adjointSubcategory ⊤ := by
  change _ = tensorUpperCentral 1
  rw [tensorUpperCentral_support k C]
  funext X
  apply propext
  have h := (B).universalDegree_eq_one_iff (fusionBasedRingData_isFusion (C := C) k).2
  exact ⟨fun hx i hi => (h i).mp (hx i hi), fun hx i hi => (h i).mpr (hx i hi)⟩

/-- The adjoint subcategory is contained in the kernel of every grading. -/
theorem FusionGrading.adjoint_le_neutral {G : Type*} [Group G] (γ : FusionGrading k C G) :
    adjointSubcategory ⊤ ≤ γ.component k C 1 := by
  rw [← fusionUniversalGrading_neutral k C]
  obtain ⟨f,hf,_⟩ := fusionUniversalGrading_lift k C γ
  intro X h i hi
  rw [← hf i, h i hi, map_one]

/-- The `n`-th term is trivial precisely when the corresponding basis
support contains just the label of the unit. -/
theorem tensorUpperCentral_trivial_iff (n : ℕ) :
    (∀ X : C, tensorUpperCentral n X ↔ IsSumOfTensorUnits X) ↔
      (B).upperCentralSeries n = {i | (B).basis i = 1} := by
  have e : {i | (B).basis i = 1} = ({fusionUnitClass k} : Set (SimpleClass C)) := by
    ext i
    change fusionClassBasis k i = 1 ↔ i = fusionUnitClass k
    rw [← fusionClassBasis_unit k, (fusionClassBasis k).injective.eq_iff]
  rw [e, tensorUpperCentral_support k C]
  simp only [← simpleSupport_unit_iff k]
  constructor
  · intro h
    ext i
    simpa only [simpleSupport.rep_iff] using h i.rep
  · intro h
    rw [h]
    exact fun _ => Iff.rfl

/-- Categorical nilpotence is equivalent to nilpotence of the full based
Grothendieck ring. No choice of numbering appears in the conclusion. -/
theorem isNilpotentFusion_iff_basedRing :
    IsNilpotentFusion C ↔ (B).IsNilpotent := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨(fusionBasedRingData_isFusion (C := C) k).2, n,
      (tensorUpperCentral_trivial_iff k C n).mp h⟩
  · rintro ⟨_,n,h⟩
    exact ⟨n,(tensorUpperCentral_trivial_iff k C n).mpr h⟩

end CatLib
