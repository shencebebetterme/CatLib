/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Comparison
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Separation
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Representatives
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.X5.Cells
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.X5Lift

/-! # Theorem 1.1 of He, Liu and Palcoux

The two connection calculations take place on the same principal
shading. The first yields the rank-two action. The second supplies
the rank-four existence and uniqueness argument.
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
theorem Principal.cells5 (i : SimpleClass A.carrier)
    (d : fusionFPDim ℂ i.rep = 3 + 6*φ) : Nonempty (AlgebraX5.Cells i.rep) := by
  rw [P.fifth i d]
  let := J.system.add 4
  let := J.system.lin 4
  obtain ⟨h,c,disp⟩ := J.system.x5
  exact (Flat.X5.transport (c := c) disp J.basis J.regular5).map AlgebraX5.Transport.cells

include J positive H pu in
/-- The two Morita classes coincide. There are seven tensor classes
distinguished by their based rings, and eleven module classes.
`Classification.based_iff` applies to arbitrary representatives.
`TableRepresentatives` gives the inducing algebras on all three parabolics. -/
theorem theorem1_1 :
    Classification C ∧ moritaClass ℂ A.carrier = moritaClass ℂ C ∧
      Nat.card (moritaClass ℂ A.carrier) = 7 ∧ TableRepresentatives H A.carrier := by
  obtain ⟨a⟩ := P.exceptional_center positive
  obtain ⟨c,eq,n⟩ := a.theorem1_1_of_cells P.seven H pu (P.cells6 J) (P.cells5 J)
  exact ⟨c,eq,n,a.table_representatives P.seven H pu (P.cells6 J) (P.cells5 J) c⟩

include J positive in
/-- The size of the Morita class follows already from the principal
presentation. The Hecke target is constructed inside the class. -/
theorem Principal.seven_classes : Nat.card (moritaClass ℂ A.carrier) = 7 := by
  obtain ⟨M,_,⟨K⟩,pv⟩ := P.hecke_dual J positive
  exact (theorem1_1 P J positive K pv).2.2.1

end CatLib.MoritaClassification
