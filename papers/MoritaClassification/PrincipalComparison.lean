module

public import papers.MoritaClassification.PrincipalIndex
public import papers.MoritaClassification.Theorems

/-! # Comparison for the principal graph of index φ⁴

Use the vertical vertex numbering of the four-graph connection.
The principal category acts on its odd category and its Morita dual
is the dual even part. Rank seven, noncommutativity on both sides,
and identification of the two relevant vertices by dimension are
consequences of the graph and the principal center data.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Principal
open CategoryTheory MonoidalCategory
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {A : FusionModel.{0,0,0} ℂ} (P : Principal A)
    {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (pu : IsPseudoUnitary C)
    (p : HeckeCenter A.carrier)
    (x : AlgebraX6.Transport (P.e 1).rep)

include x in
theorem at_largest (i : SimpleClass A.carrier) (d : fusionFPDim ℂ i.rep = 8 + 12*φ) :
    Nonempty (AlgebraX6.Transport i.rep) := by
  rw [P.largest i d]
  exact ⟨x⟩

include H pu p x

/-- The classification for an indexed principal graph with the indicated
center and connection coordinates. -/
theorem classification (y : AlgebraX5.Transport (P.e 4).rep) :
    Classification C ∧ moritaClass ℂ A.carrier = moritaClass ℂ C ∧
      Nat.card (moritaClass ℂ A.carrier) = 7 := by
  apply p.theorem1_1_of_data P.seven H pu (P.at_largest x)
  intro i d
  rw [P.fifth i d]
  exact ⟨y⟩

/-- For the Morita and even-part comparisons only the path to vertex 1
is needed. No assumptions on the dual even part occur here. -/
theorem comparison :
    AreCategoricallyMoritaEquivalent.{0,0} ℂ A.carrier C ∧
    HaveEquivalentCenters ℂ A.carrier C ∧
    ∃ e : A.carrier ≌ P.odd.partner.carrier,
      e.functor.Linear ℂ ∧ Nonempty e.functor.Monoidal :=
  HeckeCenter.theorem1_2_of_data H pu A P.odd.partner p P.seven
    (P.at_largest x) P.odd.partner_morita (P.dual_seven p P.seven)

end CatLib.MoritaClassification.Principal
