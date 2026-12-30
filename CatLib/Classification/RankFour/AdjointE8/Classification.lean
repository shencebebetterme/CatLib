/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:28:00 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Recognition
public import CatLib.Classification.RankFour.AdjointE8.ParameterClasses
public import CatLib.FusionCategory.Grothendieck.RealizationResize

/-! # Tensor classification of all complex realizations of the adjoint E₈ fusion rules -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open FusionTable FusionCenter TensorCategory ModelDimension Polynomial
local notation "L" => Model.adjointE8.table_laws
attribute [local instance] Abelian.hasFiniteBiproducts
universe u v

/-- Equality of the intrinsic dimension and the central Fibonacci scalar
is sufficient for equivalence. No pivotal structure, central lift or
trivalent basis needs to be supplied on either category. -/
theorem parameter_eq_iff (P Q : Realization ℂ L) :
    parameter P = parameter Q ↔ IsTensorEquivalent ℂ P.C Q.C := by
  refine ⟨fun h => ?_,parameter_eq_of_equivalence P Q⟩
  let P' := Realization.resize.{1,0} P
  let Q' := Realization.resize.{1,0} Q
  have e := Realization.resize_equivalent.{1,0} P
  have f := Realization.resize_equivalent.{1,0} Q
  have h' := (parameter_eq_of_equivalence P' P e).trans
    (h.trans (parameter_eq_of_equivalence Q' Q f).symm)
  obtain ⟨M,⟨X⟩,⟨Y⟩⟩ := common_frame P' Q' h'
  exact e.symm.trans ((X.equivalence Y).trans f)

theorem based_parameter_iff (P Q : Realization ℂ L) :
    P.identification.BasedEquivalent Q.identification ↔ parameter P = parameter Q :=
  (based_iff P Q).trans (parameter_eq_iff P Q).symm

theorem pivotal_parameter_iff (P Q : Realization ℂ L)
    (p : PivotalStructure P.C) (q : PivotalStructure Q.C) :
    PivotallyEquivalent ℂ p q ↔ parameter P = parameter Q :=
  (pivotal_iff_tensor ⟨P.identification⟩ p q).trans (parameter_eq_iff P Q).symm

/-- Each realization matches exactly one of the eight specified conjugates,
and the equivalence can be required to respect every label. -/
theorem unique_representative (P : Realization ℂ L) :
    ∃! p, P.identification.BasedEquivalent (representative p).identification := by
  simp only [based_parameter_iff,parameter_representative]
  exact ⟨parameter P,rfl,fun _ h => h.symm⟩

/-- The classification without a fixed numbering of simple objects. -/
theorem unique_form {C : Type*} [Category* C] [FusionCategory ℂ C]
    (h : Model.adjointE8.Represents C) :
    ∃! p, IsTensorEquivalent ℂ C (representative p).C := by
  obtain ⟨e,t⟩ := h.numbering
  let P := Realization.ofTable ℂ L C e t
  have u := unique_representative P
  simp only [based_iff] at u
  exact u

/-- Complex conjugation exchanges the two orientations and fixes the
dimension. -/
theorem parameter_star (P : Realization ℂ L) :
    parameter (P.conjugate starRingAut) = (parameter P).inverse := by
  obtain ⟨d,s⟩ := parameter_conjugate P starRingAut
  refine Parameter.ext (d.trans ?_) (s.trans ?_)
  · obtain ⟨p,hs,_⟩ := spherical (C := P.C) ⟨P.identification⟩
    let := Fintype.ofEquiv _ P.labels
    change starRingAut (TensorCategory.globalDim ℂ P.C) = TensorCategory.globalDim ℂ P.C
    rw [FusionCategory.intrinsicDim_eq ℂ P.C (fun i => p.iso.app i.rep),
      spherical_dimension_sum ℂ p hs,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow]
    exact congrArg (· ^ 2) (sphericalDimension_real p hs _)
  · exact (Complex.inv_eq_conj ((parameter P).primitive.norm'_eq_one (by decide))).symm

/-- The global dimension is a complete invariant up to complex conjugation. -/
theorem same_dimension_iff (P Q : Realization ℂ L) :
    TensorCategory.globalDim ℂ P.C = TensorCategory.globalDim ℂ Q.C ↔
      IsTensorEquivalent ℂ P.C Q.C ∨ IsTensorEquivalent ℂ P.C (Q.conjugate starRingAut).C := by
  rw [← parameter_eq_iff,← parameter_eq_iff,parameter_star]
  exact Parameter.same_dimension (parameter P) (parameter Q)

/-- The tensor forms of any one realization exhaust all eight classes. -/
theorem conjugate_equivalence (P Q : Realization ℂ L) :
    ∃ σ : ℂ ≃+* ℂ, (P.conjugate σ).identification.BasedEquivalent Q.identification := by
  obtain ⟨σ,d,s⟩ := (parameter P).transitive (parameter Q)
  obtain ⟨x,y⟩ := parameter_conjugate P σ
  exact ⟨σ,(based_parameter_iff _ _).mpr (Parameter.ext (x.trans d) (y.trans s))⟩

theorem classParameter_bijective : Function.Bijective classParameter.{u,v} := by
  constructor
  · rintro ⟨P⟩ ⟨Q⟩ eq
    exact Quotient.sound ((Realization.tensorSetoid_iff P Q).mpr ((parameter_eq_iff P Q).mp eq))
  · intro p
    let P := representative p
    exact ⟨Quotient.mk _ (Realization.resize.{u,v} P),
      (parameter_eq_of_equivalence _ _ (Realization.resize_equivalent P)).trans
        (parameter_representative p)⟩

/-- The eight parameters classify actual tensor equivalence classes,
independently of both category universes. -/
def tensorClassesEquiv : TensorClasses.{u,v} ≃ Parameter :=
  Equiv.ofBijective classParameter classParameter_bijective

theorem tensorCount : Nat.card TensorClasses.{u,v} = 8 :=
  (Nat.card_congr tensorClassesEquiv).trans Parameter.card

theorem fiberCount (p : Parameter) : Nat.card (Fiber.{u,v} p) = 1 := by
  have eq := tensor_count_fiber.{u,v} p
  rw [tensorCount] at eq
  omega

/-- Forgetting the central lift leaves precisely two tensor classes at
each admissible global dimension. -/
theorem dimensionFiberCount (z : ℂ) (hz : aeval z (principal .adjointE8) = 0) :
    Nat.card (Realization.DimensionFiber.{u,v} L z) = 2 := by
  let e : Realization.DimensionFiber.{u,v} L z ≃ {p : Parameter // p.forget = ⟨z,hz⟩} :=
    Equiv.subtypeEquiv tensorClassesEquiv fun x => by
      obtain ⟨P⟩ := x
      rw [Subtype.ext_iff]
      rfl
  exact (Nat.card_congr e).trans (Parameter.card_fiber _)

theorem pseudoUnitary_count : Nat.card (Realization.DimensionFiber.{u,v} L perron) = 2 :=
  dimensionFiberCount perron (dimensions represents).2

end CatLib.RankFour.AdjointE8
