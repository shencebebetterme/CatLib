module

public import papers.MoritaClassification.PrincipalComparison
public import papers.MoritaClassification.Modular.Dimensions

/-! # Comparison from the simultaneous dimension and twist spectrum

No S matrix entries or restriction multiplicities are required. The
graph supplies the base rank for modular recognition. We allow any
numbering of the center affording the indicated pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
attribute [local instance] centerRigid fusionCategory_center

/-- The list in Appendix B of Palcoux, with the spherical normalization. -/
structure CenterPairs (D : Type*) [Category* D] [FusionCategory ℂ D] where
  p : PivotalStructure D
  spherical : p.IsSpherical
  labels : Fin 29 ≃ SimpleClass (Center D)
  dims : ∀ i, ribbonSimpleDimension (ribbonCenterOfSpherical ℂ p spherical) (labels i) =
    ((scaledS i 0 / scaledS 0 0 : ℝ) : ℂ)
  z : ℂ
  prim : IsPrimitiveRoot z 60
  emb : (φ : ℂ) = 1 + z^12 + z^48
  twists : ∀ i, twistScalar ℂ (ribbonCenterOfSpherical ℂ p spherical) (labels i) =
    z ^ twistExponent i

namespace Principal

variable {A : FusionModel.{0,0,0} ℂ} (P : Principal A)
    {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (pu : IsPseudoUnitary C)
    (s : CenterPairs A.carrier)
    (x : AlgebraX6.Transport (P.e 1).rep)

def center (P : Principal A) (s : CenterPairs A.carrier) : HeckeCenter A.carrier :=
  (HeckeSpectrum.of_dimensions s.p s.spherical s.labels s.dims s.z s.prim s.emb s.twists).toCenter
    (.inr P.rank)

include H pu s x

theorem classification_of_pairs (y : AlgebraX5.Transport (P.e 4).rep) :
    Classification C ∧ moritaClass ℂ A.carrier = moritaClass ℂ C ∧
      Nat.card (moritaClass ℂ A.carrier) = 7 :=
  P.classification H pu (P.center s) x y

theorem comparison_of_pairs :
    AreCategoricallyMoritaEquivalent.{0,0} ℂ A.carrier C ∧
    HaveEquivalentCenters ℂ A.carrier C ∧
    ∃ e : A.carrier ≌ P.odd.partner.carrier,
      e.functor.Linear ℂ ∧ Nonempty e.functor.Monoidal :=
  P.comparison H pu (P.center s) x

end Principal
end CatLib.MoritaClassification
