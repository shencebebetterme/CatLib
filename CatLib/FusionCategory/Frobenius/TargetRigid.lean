/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:16:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TargetTags

/-! # Duals and traces on the marked target -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type 1} [Category.{0} C] {k : Type} [Field k] [FusionCategory k C]

namespace TargetTags
variable (P : TargetTags k C)

@[instance_reducible] def liftPair (X Y : Obj P) [ExactPairing ((eval P).obj X) ((eval P).obj Y)] :
    ExactPairing X Y where
  coevaluation' := InducedCategory.homMk (η_ ((eval P).obj X) ((eval P).obj Y))
  evaluation' := InducedCategory.homMk (ε_ ((eval P).obj X) ((eval P).obj Y))
  coevaluation_evaluation' := InducedCategory.hom_ext
    (ExactPairing.coevaluation_evaluation ((eval P).obj X) ((eval P).obj Y))
  evaluation_coevaluation' := InducedCategory.hom_ext
    (ExactPairing.evaluation_coevaluation ((eval P).obj X) ((eval P).obj Y))

instance rigid : RigidCategory (Obj P) where
  rightDual X := {
    rightDual := tag P _ ((mark P X).map P.dual)
    exact := by
      letI : ExactPairing ((eval P).obj X) ((eval P).obj (tag P _ ((mark P X).map P.dual))) :=
        HasRightDual.exact (X := (eval P).obj X)
      exact liftPair P _ _ }
  leftDual X := {
    leftDual := tag P (ᘁ((eval P).obj X)) none
    exact := by
      letI : ExactPairing ((eval P).obj (tag P (ᘁ((eval P).obj X)) none)) ((eval P).obj X) :=
        HasLeftDual.exact (Y := (eval P).obj X)
      exact liftPair P _ _ }

instance fusion : FusionCategory k (Obj P) := by
  let e := equivalence P
  letI : e.functor.Additive := inferInstanceAs (eval P).Additive
  letI : e.functor.Linear k := inferInstanceAs ((eval P).Linear k)
  letI : e.functor.Monoidal := strict P
  letI : HasFiniteProducts (Obj P) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (eval P)⟩
  letI := abelianOfEquivalence (eval P)
  letI := monoidalPreadditive_of_faithful (eval P)
  have ss := isFiniteSemisimple_of_equivalence e
    (IsMultifusionCategory.semisimple (k := k) (C := C))
  letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  letI : Finite (SimpleClass (Obj P)) :=
    Finite.of_equiv (SimpleClass C) (SimpleClass.equivOfEquivalence e).symm
  letI : LocallyFinite k (Obj P) :=
    { hom_finite := fun X Y => FiniteDimensional.of_injective
        ((eval P).mapLinearMap k) (eval P).map_injective
      finite_length := fun X => (ss X).hasFiniteLength }
  letI : MonoidalLinear k (Obj P) := MonoidalLinear.ofFaithful k (eval P)
  letI : IsMultitensorCategory k (Obj P) := {}
  letI := IsFusionCategory.ofSemisimple k (Obj P) ss (unit_scalars_of_equivalence k e)
  exact FusionCategory.ofExisting k (Obj P)

def pivot (p : PivotalStructure C) : PivotalStructure (Obj P) where
  iso := NatIso.ofComponents (fun X => InducedCategory.isoMk (p.iso.app ((eval P).obj X)))
    (fun f => InducedCategory.hom_ext (p.iso.hom.naturality ((eval P).map f)))
  tensor X Y := InducedCategory.hom_ext (p.tensor ((eval P).obj X) ((eval P).obj Y))

theorem trace (p : PivotalStructure C) {X : Obj P} (f : X ⟶ X) :
    comparisonTrace k (pivot P p).iso X f =
      comparisonTrace k p.iso ((eval P).obj X) ((eval P).map f) := by
  apply (TensorCategory.unitEndEquiv C k).injective
  apply End.ext
  change quantumDimension k (f ≫ (pivot P p).iso.hom.app X) • 𝟙 (𝟙_ C) =
    quantumDimension k ((eval P).map f ≫ p.iso.hom.app ((eval P).obj X)) • 𝟙 (𝟙_ C)
  have e := congrArg ((eval P).map) (quantumDimension_asHom k (f ≫ (pivot P p).iso.hom.app X))
  rw [Functor.map_smul,(eval P).map_id] at e
  exact e.symm.trans (quantumDimension_asHom k _)


theorem dual_mem {X : Obj P} (x : Word P X) : Word P (Xᘁ : Obj P) := by
  rw [← recover P x]
  exact word_mem P (P.dual (get P x))

end TargetTags
end CatLib.Frobenius
