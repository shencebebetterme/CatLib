module

public import papers.MoritaClassification.Flat.X6.Cells
public import papers.MoritaClassification.Horizontal.X6Lift
public import papers.MoritaClassification.Horizontal.Corner
public import papers.MoritaClassification.Palcoux.Center

/-! # Theorem 1.2 of He, Liu and Palcoux

The source is specified by the principal graph, the elementary
four-graph connection and positivity. The target is any positive
realization of the Fibonacci Hecke generator rules of type A₃.
Only the path to vertex 1 is used in the comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory
open scoped Classical goldenRatio
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000

variable {A : FusionModel.{0,0,0} ℂ} (P : Principal A)
    {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B] [IsIdempotentComplete B]
    {V : Horizontal.Vertex → B} {G : B ⥤ B} [G.Additive] [G.Linear ℂ]
    {g : Connection.Vertical V G Horizontal.edge}
    {L : A.carrier ⥤ B ⥤ B} [L.LaxMonoidal]
    (J : Horizontal.Corner g (fun i => (P.e i).rep) L)
    (positive : IsPseudoUnitary A.carrier)
    {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (pu : IsPseudoUnitary C)

include J in
theorem Principal.cells6 (i : SimpleClass A.carrier)
    (d : fusionFPDim ℂ i.rep = 8 + 12*φ) : Nonempty (AlgebraX6.Cells i.rep) := by
  rw [P.largest i d]
  let := J.system.add 1
  let := J.system.lin 1
  obtain ⟨h,c,disp⟩ := J.system.x6
  exact Flat.X6.cells (c := c) disp J.basis J.regular6

include J positive in
/-- The connection supplies a positive Hecke realization as the dual
of a two-simple module. Its construction needs no chosen Hecke category. -/
theorem Principal.hecke_dual :
    ∃ M : SemisimpleModuleModel.{0} ℂ A.carrier, Nat.card (SimpleClass M.carrier) = 2 ∧
      Nonempty (HeckeRules M.partner.carrier) ∧ IsPseudoUnitary M.partner.carrier := by
  obtain ⟨a⟩ := P.exceptional_center positive
  exact a.hecke_partner P.seven (a.exceptional_two (a.exceptional_iff.mp P.seven) (P.cells6 J))

include J positive in
theorem Principal.unique_hecke :
    ∃! x : TensorClass.{0} ℂ, ∃ D : FusionModel.{0,0,0} ℂ,
      D.tensorClass = x ∧ Nonempty (HeckeRules D.carrier) ∧ IsPseudoUnitary D.carrier := by
  obtain ⟨M,_,⟨K⟩,pv⟩ := P.hecke_dual J positive
  refine ⟨M.partner.tensorClass,⟨M.partner,rfl,⟨K⟩,pv⟩,?_⟩
  rintro x ⟨D,rfl,⟨H⟩,pu⟩
  obtain ⟨E,mon,_,lin,_⟩ := H.equivalence_of_positive K pu pv
  exact FusionModel.tensorClass_eq.mpr ⟨E,lin,mon⟩

include J positive H pu in
/-- The principal even category is Morita equivalent to the positive
Hecke category. Their centers are braided equivalent, and the even
parts are linearly monoidally equivalent. -/
theorem theorem1_2 :
    AreCategoricallyMoritaEquivalent.{0,0} ℂ A.carrier C ∧
    HaveEquivalentCenters ℂ A.carrier C ∧
    ∃ e : A.carrier ≌ P.odd.partner.carrier,
      e.functor.Linear ℂ ∧ Nonempty e.functor.Monoidal := by
  obtain ⟨a⟩ := P.exceptional_center positive
  exact HeckeCenter.theorem1_2_of_cells H pu A P.odd.partner a P.seven
    (P.cells6 J) P.odd.partner_morita (P.dual_seven a P.seven)

end CatLib.MoritaClassification
