module

public import CatLib.FusionCategory.Frobenius.CentralWiring
public import CatLib.FusionCategory.Frobenius.TargetPlaces
import all CatLib.FusionCategory.Frobenius.LocalTrace

/-! # Exceptional places with independent marks in the two matrix products -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralLift
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D E R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} R]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E] [FusionCategory ℂ R]
    (S : DeligneTensorProduct.{0,1} ℂ D Dᴹᵒᵖ R)
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)
    (e : D ≌ Center C) [e.functor.Linear ℂ]
    {I H : Type} {L : I → D}
open FusionTree FusionTree.Exterior
variable [S.tensor.obj.Monoidal]
    {p : PivotalStructure D} {δ : ℂ} {ar : H → Arrow L} {w : AbsoluteValue ℂ ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)

open DiagonalObject NumberField
variable [Fintype (SimpleClass C)] [e.functor.Monoidal] [T.tensor.obj.Monoidal]
    [e.inverse.Monoidal] [e.inverse.Additive] [e.inverse.Linear ℂ]
    (t : ∀ i, Partner L i) (hm : SumFrame.Mates t l w)

variable (r : PivotalStructure C)

def Fitted : Prop :=
  ∃ (P : Presentations ℂ (line S L))
    (x : ∀ i, SumFrame L (e.inverse.obj (power (SourceMark.start C) i)))
    (y : SumFrame L (e.inverse.obj (centralGenerator C)))
    (z : SumFrame L (e.inverse.obj (𝟙_ (Center C))))
    (j : ∀ i : SimpleClass (Center C), SumFrame L (e.inverse.obj i.rep)),
    Requirements S T e P hp hw hz hd h t x y z j r

include hm in
theorem fitted_bound (hr : r.IsSpherical) (v : FinitePlace (pivotalDimensionField r))
    (he : ∀ a : pivotalDimensionField r, (w (a : ℂ) : ℝ) = v a)
    (ht : HasSphericalCompleteness w) (hu : Function.Surjective w)
    (m : Fitted S T e hp hw hz hd h t r) (i : SimpleClass C) :
    v (fieldSumSquares r / simpleDimension r i) ≤ 1 := by
  obtain ⟨P,x,y,z,j,hh⟩ := m
  exact local_bound S T e P hp hw hz hd h t hm x y z j r hr v he ht hu hh i

end CatLib.Frobenius.CentralLift

namespace CatLib.Frobenius.RecoupledCenter
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open FusionTree BraidCoordinates Contraction DeligneTensorProduct NumberField
open scoped NNReal Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor
  RigidForm.fusion RigidForm.rigid line_simple RecouplingPresentation.monoidal
  RecouplingPresentation.linear braiding fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (P : RecouplingPresentation ℂ (Center C)) (p : PivotalStructure C) (hp : p.IsSpherical)
    (q : BraidCoordinates.Pairings P.form) {cup cap : P.I → ℂˣ}

def MarkedTargets (cup cap : P.I → ℂˣ) : Prop :=
  letI := P.equiv.inverseMonoidal
  letI : P.equiv.inverse.Additive := Functor.additive_of_preserves_binary_products _
  letI : P.equiv.inverse.Linear ℂ := Equivalence.inverseLinear (R := ℂ) P.equiv
  ∀ v ∈ exceptionalPlaces p, ∀ w : AbsoluteValue ℂ ℝ≥0,
    (∀ z : pivotalDimensionField p, (w (z : ℂ) : ℝ) = v z) →
    ∀ hw : IsNonarchimedean w, HasSphericalCompleteness w → Function.Surjective w →
    ∀ (d : FusionTree P.I × FusionTree P.I → ℕ) (l : Lattice ℂ P.form.line d)
      (h : WordLattice (ribbon P p hp).toBraidingTwist.toPivotal (factor P p hp)
        (moves P.form cup cap) w l),
    CentralLift.Fitted (ofFusion ℂ P.form.Space P.form.Spaceᴹᵒᵖ) (ofFusion ℂ C Cᴹᵒᵖ)
      P.equiv (ribbon P p hp).isSpherical hw (factor_ne P p hp) (factor_le P p hp hw) h
      (Partner.extend (BraidCoordinates.Pairings.partner P.form q)) p

theorem marked_ratio_of_links
    (hr : BraidCoordinates.Pairings.Realizes P.form q cup cap)
    (hl : IntegralLinks ℂ (ribbon P p hp).toBraidingTwist.toPivotal (VacuumArrows P.form cup cap))
    (ht : MarkedTargets P p hp q cup cap)
    (v : FinitePlace (pivotalDimensionField p)) (i : SimpleClass C) :
    v (fieldSumSquares p / simpleDimension p i) ≤ 1 := by
  by_cases hv : v ∈ exceptionalPlaces p
  · let := SimpleClass.fintype ℂ P.form.Space
    let := P.equiv.inverseMonoidal
    let : P.equiv.inverse.Additive := Functor.additive_of_preserves_binary_products _
    let : P.equiv.inverse.Linear ℂ := Equivalence.inverseLinear (R := ℂ) P.equiv
    obtain ⟨w,hw,hn,hs,hu,d,l,h⟩ := word_lattice_of_links P.form cup cap
      (ribbon P p hp) (modular P p hp) v (factor P p hp) rfl hl
    exact CentralLift.fitted_bound (ofFusion ℂ P.form.Space P.form.Spaceᴹᵒᵖ) (ofFusion ℂ C Cᴹᵒᵖ)
      P.equiv (ribbon P p hp).isSpherical hn (factor_ne P p hp) (factor_le P p hp hn) h
      (Partner.extend (BraidCoordinates.Pairings.partner P.form q))
      (BraidCoordinates.Pairings.mates P.form q hr h) p hp v hw hs hu
      (ht v hv w hw hn hs hu d l h) i
  · exact ratio_le_one_off_exceptional p v hv i


theorem marked_ratio
    (hr : BraidCoordinates.Pairings.Realizes P.form q cup cap)
    (ha : BraidExpansion ℂ (ribbon P p hp) (VacuumArrows P.form cup cap))
    (hc : HighUnitBraidCharacters ℂ P.form.Space)
    (ht : MarkedTargets P p hp q cup cap)
    (v : FinitePlace (pivotalDimensionField p)) (i : SimpleClass C) :
    v (fieldSumSquares p / simpleDimension p i) ≤ 1 := by
  exact marked_ratio_of_links P p hp q hr
    (integral_links_of_characters (k := ℂ) (C := P.form.Space) (R := VacuumArrows P.form cup cap)
      (ribbon P p hp) ha hc) ht v i

def MarkedInputs : Prop :=
  HighUnitBraidCharacters ℂ P.form.Space ∧
    ∃ (a : BraidCoordinates.Pairings P.form) (u v : P.I → ℂˣ),
      BraidCoordinates.Pairings.Realizes P.form a u v ∧
      BraidExpansion ℂ (ribbon P p hp) (VacuumArrows P.form u v) ∧ MarkedTargets P p hp a u v

theorem marked_spherical_of_links {cup cap : P.I → ℂˣ}
    (hr : BraidCoordinates.Pairings.Realizes P.form q cup cap)
    (hl : IntegralLinks ℂ (ribbon P p hp).toBraidingTwist.toPivotal (VacuumArrows P.form cup cap))
    (ht : MarkedTargets P p hp q cup cap) : SphericalDivisibility p := by
  intro X _
  let i := SimpleClass.of X
  have hi : IsIntegral ℤ (fieldSumSquares p / simpleDimension p i) :=
    (isIntegral_iff_finitePlace_le_one _).mpr fun v =>
      marked_ratio_of_links P p hp q hr hl ht v i
  have he : (simpleDimension p i : ℂ) = pivotalDimension ℂ p X :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
      (pivotalDimension_iso p (SimpleClass.repOfIso X))
  have hz := (isIntegral_algebraMap_iff (B := ℂ)).mpr hi
  change IsIntegral ℤ ((fieldSumSquares p / simpleDimension p i : pivotalDimensionField p) : ℂ) at hz
  rw [IntermediateField.coe_div, coe_fieldSumSquares, he] at hz
  exact hz

theorem marked_spherical (h : MarkedInputs P p hp) : SphericalDivisibility p := by
  obtain ⟨hc,q,u,v,hr,ha,ht⟩ := h
  exact marked_spherical_of_links P p hp q hr
    (integral_links_of_characters (k := ℂ) (C := P.form.Space) (R := VacuumArrows P.form u v)
      (ribbon P p hp) ha hc) ht

def AllMarkedInputs : Prop :=
  ∀ (B : Type 1) [Category.{0} B] [FusionCategory ℂ B] [Fintype (SimpleClass B)]
    (r : PivotalStructure B) (hs : r.IsSpherical),
    MarkedInputs (FusionCategory.recouplingPresentation ℂ (Center B)) r hs

theorem marked_divisibility (h : AllMarkedInputs) (A : Type*) [Category* A] [FusionCategory ℂ A] :
    Divisibility A := by
  apply divisibility_of_spherical
  intro B _ _ _ r hs
  exact marked_spherical _ r hs (h B r hs)

end CatLib.Frobenius.RecoupledCenter
