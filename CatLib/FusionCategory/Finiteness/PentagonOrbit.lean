/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:25:26 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.MultifusionOrbit
public import CatLib.FusionCategory.Deformation.MultifusionAssociatorRigidity
public import CatLib.AlgebraicGeometry.QuadraticDescent

/-!
# Descent on the full pentagon locus

The space of three-cochains is finite-dimensional. The linearized
pentagon is the third cocycle equation, so exactness in the multifusion
case gives a tangent-surjective orbit map. This works on the entire
pentagon locus, including noninvertible solutions and omitting unitors.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.TensorGauge
open CategoryTheory MonoidalCategory CatLib.Affine MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [MultifusionCategory k C]

/-- The ambient affine variety of solutions of the pentagon. -/
abbrev Locus (C : Type*) [Category* C] [MonoidalCategory C] := {z : AssociatorCochain C // Pentagon C z}

/-- The gauge orbit map has surjective differential on the pentagon locus. -/
theorem surjective_differential [Module.Finite k (End (curriedTensor C))]
    [Module.Finite k (AssociatorCochain C)]
    (f : familyAlgebra k (Subtype.val : Locus C → AssociatorCochain C) →ₐ[k]
      UnitsAlgebra k (End (curriedTensor C)))
    (he : ((unitParameters k (End (curriedTensor C))).eval 1).comp f =
      Family.point k (Subtype.val : Locus C → AssociatorCochain C)
        ⟨cochain 1, pentagon 1⟩)
    (df : ∀ a i, ((unitParameters k (End (curriedTensor C))).tangent a
      (f (Family.coord k (Subtype.val : Locus C → AssociatorCochain C) i))).snd =
        (Module.finBasis k (AssociatorCochain C)).coord i (d₂ (𝟭 C) k a.asHom)) :
    TangentSurjective f ((unitParameters k (End (curriedTensor C))).eval 1) := by
  classical
  let E := End (curriedTensor C)
  let P := unitParameters k E
  let w : Locus C → AssociatorCochain C := Subtype.val
  let x : Locus C := ⟨cochain 1, pentagon 1⟩
  apply LiftsDualPoints.tangentSurjective
  intro p hp
  have reg := Family.regular k w x p (hp.trans he)
  have hz := regular_pentagon reg (fun x => x.property) one_apply ()
  have hm : Family.variation k w p ∈ LinearMap.range (d₂ (𝟭 C) k) := by
    rw [multifusion_range_d₂_eq_ker_d₃]
    exact hz
  obtain ⟨a,ha⟩ := hm
  let r : E := End.of a
  refine ⟨P.tangent r, P.residue r, Family.hom_ext k w fun i => ?_⟩
  apply TrivSqZeroExt.ext
  · exact DFunLike.congr_fun (show (residueDual k).comp ((P.tangent r).comp f) =
      (residueDual k).comp p by rw [← AlgHom.comp_assoc, P.residue, hp]; rfl) _
  · rw [AlgHom.comp_apply]
    refine (df r i).trans ?_
    change (Module.finBasis k (AssociatorCochain C)).coord i (d₂ (𝟭 C) k a) = _
    rw [ha]
    simp [Family.variation, Module.Basis.coord_apply, Finsupp.single_apply]

/-- When the chosen coordinates express the pentagon over the algebraic
numbers, one can move the associator by a gauge to a number field. -/
theorem exists_numberField_cochain {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (AssociatorCochain C))
    (recover : ∀ x : Locus C, ∀ z : ι → k, (∀ p : MvPolynomial ι (algebraicClosure ℚ k),
      aeval (fun i => b.coord i x.val) p = 0 → aeval z p = 0) →
      Pentagon C (∑ i, z i • b i)) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧
      ∃ g : TensorGauge C, ∀ i, b.coord i g.cochain ∈ K := by
  classical
  let E := End (curriedTensor C)
  have : Module.Finite k (curriedTensor C ⟶ curriedTensor C) := finite_twoCochain k (𝟭 C)
  have : Module.Finite k E := End.linearEquiv.symm.finiteDimensional
  have := finite_associatorCochain k C
  have := UnitsAlgebra.isDomain k E
  have := UnitsAlgebra.finiteType k E
  have := UnitsAlgebra.formallySmooth k E
  let P := unitParameters k E
  let w : Locus C → AssociatorCochain C := Subtype.val
  let u : TensorGauge C → Locus C := fun g => ⟨g.cochain, g.pentagon⟩
  have := familyAlgebra_finiteType k w
  obtain ⟨f, hf, df⟩ := Family.exists_pullback (u := u) (v := w) (regular k C)
  have ht := surjective_differential k C f (hf 1) df
  refine exists_numberField_of_tangent (Family.point k w)
    (Family.point_injective k w Subtype.val_injective) (fun x i => b.coord i (w x))
    (Family.exists_polynomial w b) ?_ f (P.eval 1) ht u ?_
  · intro x z hz
    refine ⟨⟨_, recover x z hz⟩, ?_⟩
    funext i
    simp [w, Module.Basis.coord_apply, Finsupp.single_apply]
  · intro q
    obtain ⟨g, rfl⟩ := (UnitsAlgebra.equiv k E).symm.surjective q
    exact ⟨g, hf g⟩

end CatLib.DavydovYetter.TensorGauge
