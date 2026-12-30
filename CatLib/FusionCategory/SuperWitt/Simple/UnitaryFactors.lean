/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:56:24 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Unitarity
public import CatLib.FusionCategory.Signature.Product
public import CatLib.FusionCategory.SuperWitt.Simple.OrdinaryPieces
public import CatLib.FusionCategory.SuperWitt.Simple.Intrinsic
public import CatLib.FusionCategory.SuperWitt.UnitaryProduct
public import CatLib.FusionCategory.SuperWitt.UnitaryReduction
public import CatLib.FusionCategory.Witt.UnitaryCenter

/-! # Unitarity tests on s-simple factors

For a slightly degenerate braided fusion category over the complex numbers
without nontrivial Tannakian subcategories, the s-simple factors detect
both pseudo-unitarity and the existence of a unitary model. Pointed factors
always have a unitary model.

Consequently equality of the two Witt subgroups can be tested on
completely anisotropic s-simple representatives. This is a criterion for
an equality of subgroups. It leaves the unitarity of general pseudo-unitary
fusion categories open.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory ClosedSimpleClasses GradedHilbert TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000

namespace SuperWitt
variable (X : Model ℂ) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C

private theorem unitary_pointed {T : Sub} (l : T ≤ P) :
    Nonempty (UnitaryModel T.Category) := by
  let := PointedFusionCategory.ofExisting ℂ (P).Category (invertibles_pointed ℂ X.C)
  exact UnitaryModel.of_embedding (braidedInclusion l).F (braidedInclusion l).ff
    (PointedFusionCategory.unitaryModel (P).Category)

private theorem top_test (p : Sub → Prop) :
    (∀ T ∈ factors X (⊤ ⊔ E), p (⊤ ⊓ T)) ↔ ∀ T ∈ factors X ⊤, p T := by
  simp only [top_inf_eq,top_sup_eq]

variable (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C)
include nt

/-- The criterion for a subcategory uses its own factors. It also applies
when the ambient transparent line does not belong to the subcategory. -/
theorem unitaryModel_subcategory_iff (S : Sub) :
    Nonempty (UnitaryModel S.Category) ↔
      ∀ T ∈ factors X (S ⊔ E), Nonempty (UnitaryModel (S ⊓ T).Category) := by
  have step {R U : Sub} (_ : R ≤ S) (a : R ⊓ E ≤ U) (b : U ≤ R) :
      Nonempty (UnitaryModel R.Category) ↔ Nonempty (UnitaryModel U.Category) ∧
        Nonempty (UnitaryModel (R ⊓ U.centralizer).Category) := by
    by_cases n : E ≤ R
    · exact (split X nt ((inf_eq_right.mpr n).ge.trans a) b).unitaryModel_iff
    · exact (ordinarySplit X nt n b).unitaryModel_iff
  rw [iff_restricted_factors X nt S (fun T => Nonempty (UnitaryModel T.Category)) step]
  exact and_iff_right (unitary_pointed X inf_le_right)

theorem pseudoUnitary_subcategory_iff (S : Sub) :
    IsPseudoUnitary S.Category ↔ ∀ T ∈ factors X (S ⊔ E), IsPseudoUnitary (S ⊓ T).Category := by
  have step {R U : Sub} (_ : R ≤ S) (a : R ⊓ E ≤ U) (b : U ≤ R) :
      IsPseudoUnitary R.Category ↔ IsPseudoUnitary U.Category ∧
        IsPseudoUnitary (R ⊓ U.centralizer).Category := by
    by_cases n : E ≤ R
    · exact (split X nt ((inf_eq_right.mpr n).ge.trans a) b).pseudoUnitary_iff
    · exact (ordinarySplit X nt n b).pseudoUnitary_iff
  rw [iff_restricted_factors X nt S (fun T => IsPseudoUnitary T.Category) step]
  exact and_iff_right (unitary_pointed X (T := S ⊓ P) inf_le_right).some.pseudoUnitary

theorem unitaryModel_iff_factors :
    Nonempty (UnitaryModel X.C) ↔ ∀ T ∈ factors X ⊤, Nonempty (UnitaryModel T.Category) := by
  have e := ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr
    ⟨topBraidedEquivalence ℂ X.C⟩).isTensorEquivalent.unitaryModel_iff
  exact (e.symm.trans (unitaryModel_subcategory_iff X nt ⊤)).trans
    (top_test X (fun T => Nonempty (UnitaryModel T.Category)))

theorem pseudoUnitary_iff_factors :
    IsPseudoUnitary X.C ↔ ∀ T ∈ factors X ⊤, IsPseudoUnitary T.Category := by
  have e := ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr
    ⟨topBraidedEquivalence ℂ X.C⟩).isTensorEquivalent.pseudoUnitary_iff
  exact (e.symm.trans (pseudoUnitary_subcategory_iff X nt ⊤)).trans
    (top_test X (fun T => IsPseudoUnitary T.Category))

end SuperWitt

theorem SuperWitt.unitarizableSubgroup_eq_iff_ssimple :
    SuperWitt.unitarizableSubgroup = SuperWitt.pseudoUnitarySubgroup ↔
    (∀ X : SuperWitt.Model ℂ, IsCompletelyAnisotropic ℂ X.C →
      SuperWitt.SSimple (⊤ : ClosedSimpleClasses ℂ X.C) →
      IsPseudoUnitary X.C → Nonempty (UnitaryModel X.C)) := by
  rw [SuperWitt.unitarizableSubgroup_eq_iff]
  constructor
  · exact fun h X a _ => h X a
  intro h X a p
  let := SimpleClass.fintype ℂ X.C
  have nt := SuperWitt.no_tannakian X a
  apply (SuperWitt.unitaryModel_iff_factors X nt).mpr
  intro T t
  have b := ((SuperWitt.mem_factors X).mp t).1
  exact h (SuperWitt.piece X T b.center nt)
    (SuperWitt.piece_anisotropic X b.center a) (SuperWitt.piece_simple X nt b)
    ((SuperWitt.pseudoUnitary_iff_factors X nt).mp p T t)

theorem Witt.unitarizableSubgroup_eq_iff_ssimple :
    Witt.unitarizableSubgroup = Signature.unitary ↔
    (∀ X : SuperWitt.Model ℂ, IsCompletelyAnisotropic ℂ X.C →
      SuperWitt.SSimple (⊤ : ClosedSimpleClasses ℂ X.C) →
      IsPseudoUnitary X.C → Nonempty (UnitaryModel X.C)) := by
  rw [Witt.unitarizableSubgroup_eq_iff,
    SuperWitt.unitaryModel_of_pseudoUnitary_iff_anisotropic,
    ← SuperWitt.unitarizableSubgroup_eq_iff,
    SuperWitt.unitarizableSubgroup_eq_iff_ssimple]

namespace SuperWitt
open CondensableAlgebraClass
variable (X : Model ℂ) {A : X.C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (m : IsMax (of h))

include m

/-- A single maximal condensation reduces unitarizability of an arbitrary
super-Witt class to the ordinary Hilbert-model tests on its s-simple factors. -/
theorem mem_unitarizable_iff_local_factors :
    let Y := X.condense A h
    letI := SimpleClass.fintype ℂ Y.C
    classOf X ∈ unitarizableSubgroup ↔
      ∀ T ∈ factors Y ⊤, Nonempty (UnitaryModel T.Category) := by
  let Y := X.condense A h
  let := SimpleClass.fintype ℂ Y.C
  have a := (condense_anisotropic_iff X h).mpr m
  rw [condensation X A h,mem_unitarizable_iff _ a]
  exact unitaryModel_iff_factors Y (no_tannakian Y a)

/-- The same factors test membership in the pseudo-unitary subgroup. -/
theorem mem_pseudoUnitary_iff_local_factors :
    let Y := X.condense A h
    letI := SimpleClass.fintype ℂ Y.C
    classOf X ∈ pseudoUnitarySubgroup ↔ ∀ T ∈ factors Y ⊤, IsPseudoUnitary T.Category := by
  let Y := X.condense A h
  let := SimpleClass.fintype ℂ Y.C
  have a := (condense_anisotropic_iff X h).mpr m
  rw [condensation X A h,mem_pseudoUnitary_iff _ a]
  exact pseudoUnitary_iff_factors Y (no_tannakian Y a)

end SuperWitt

end CatLib
