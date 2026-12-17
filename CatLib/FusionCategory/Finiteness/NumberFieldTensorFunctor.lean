/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:42:47 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.NumberFieldMultifusion
public import CatLib.FusionCategory.Finiteness.TensoratorFrames

/-!
# Number-field coordinates for tensor functors (EGNO 9.1.8)

The orbit argument makes the binary comparison algebraic in compatible
frames. The unit comparison is then forced to be algebraic by the left
unit equation. A single number field suffices for both categories,
the functor, and all inverse coherence maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory Semisimple AlgebraicFrame Filter
open Functor.Monoidal Functor.LaxMonoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [MultifusionCategory k C] [MultifusionCategory k D]
    (P : AlgebraicTensorCoordinates k C) (Q : AlgebraicTensorCoordinates k D)
    (F : C ⥤ D) [F.Additive] [F.Linear k] (H : ImageFrames k F)

/-- In arbitrary compatible simple frames the gauge class contains an
algebraic tensorator. The natural isomorphism is monoidal by
`Compatible.isMonoidal`. -/
theorem exists_algebraic_tensorator (m : F.Monoidal) :
    ∃ n : F.Monoidal, (∃ e : F ≅ F, Compatible (tensorator F m) (tensorator F n) e) ∧
      AlgebraicPair P Q F H (tensorator F n) := by
  classical
  have := finite_twoCochain k F
  have h := (spanning_algebraicPair P Q F H).span
  let b := Module.Basis.ofSpan h
  have hb : ∀ i, AlgebraicPair P Q F H (b i) := fun i =>
    Module.Basis.ofSpan_subset h (Set.mem_range_self i)
  let := FiniteDimensional.fintypeBasisIndex b
  obtain ⟨K, nf, n, e, hn⟩ := exists_numberField_tensorator k F m b
    (algebraicCoefficients_associativityForm P Q F H b hb)
  refine ⟨n, e, ?_⟩
  intro X Y A B
  let L : TwoCochain F →ₗ[k] (F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y)) :=
    { toFun := fun t => t.atPair X Y
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have eq : (tensorator F n).atPair X Y =
      ∑ i, b.coord i (tensorator F n) • (b i).atPair X Y := by
    conv_lhs => change L (tensorator F n); rw [← b.sum_repr (tensorator F n), map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [eq]
  exact defined_sum fun i => (hb i A B).smul (le_algebraicClosure ℚ k K (hn i))

/-- The unit comparison is uniquely recovered by a linear equation with
algebraic coefficients once the tensorator is algebraic. -/
theorem algebraic_unit_comparison [n : F.Monoidal]
    (h : AlgebraicPair P Q F H (tensorator F n)) :
    Q.unit.Defined (P.unit.map F H) (εIso F).hom := by
  let V := P.unit.map F H
  let r := μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom
  have hr : (V.tensor Q.binary V).Defined V r :=
    (h P.unit P.unit).comp ((P.left P.unit).map F H)
  have : IsIso r := by unfold r; infer_instance
  let L : (𝟙_ D ⟶ F.obj (𝟙_ C)) →ₗ[k] (𝟙_ D ⊗ F.obj (𝟙_ C) ⟶ F.obj (𝟙_ C)) :=
    (Linear.rightComp k _ r).comp ((tensorRight (F.obj (𝟙_ C))).mapLinearMap k)
  apply defined_of_injective L (D := Q.unit.tensor Q.binary V) (E := V)
  · intro a b he
    have eq : a ▷ F.obj (𝟙_ C) = b ▷ F.obj (𝟙_ C) := (cancel_mono r).mp he
    have ex : a ▷ (𝟙_ D) = b ▷ (𝟙_ D) := by
      apply (cancel_mono (F.obj (𝟙_ C) ◁ (εIso F).hom)).mp
      rw [← whisker_exchange, ← whisker_exchange, eq]
    exact (cancel_epi (ρ_ _).hom).mp (by rw [← rightUnitor_naturality, ex, rightUnitor_naturality])
  · intro a ha
    change (Q.unit.tensor Q.binary V).Defined V (a ▷ F.obj (𝟙_ C) ≫ r)
    rw [← tensorHom_id]
    exact (ha.tensor Q.binary V.defined_id).comp hr
  · have e : L (εIso F).hom = (λ_ (F.obj (𝟙_ C))).hom := (left_unitality F _).symm
    rw [e]
    exact Q.left V

/-- Finite simple matrix data of the functor, including both directions
of the unit and binary comparisons. -/
def TensorFunctorDefinedOver (n : F.Monoidal) (K : IntermediateField ℚ k) : Prop :=
  letI := n
  (∀ i, (H i).DefinedOver (H i) K (𝟙 _)) ∧
  Q.unit.IsoOver (P.unit.map F H) K (εIso F) ∧
  ∀ i j : SimpleClass C,
    (((simple k i).map F H).tensor Q.binary ((simple k j).map F H)).IsoOver
      (((simple k i).tensor P.binary (simple k j)).map F H) K (μIso F i.rep j.rep)

theorem eventually_tensorFunctorDefinedOver [n : F.Monoidal]
    (h : AlgebraicPair P Q F H (tensorator F n)) :
    ∀ᶠ S : Finset (algebraicClosure ℚ k) in atTop,
      TensorFunctorDefinedOver P Q F H n (fieldOfScalars S) := by
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  have unit := algebraic_unit_comparison P Q F H h
  have pair (i j : SimpleClass C) :
      (((simple k i).map F H).tensor Q.binary ((simple k j).map F H)).Defined
        (((simple k i).tensor P.binary (simple k j)).map F H) (μIso F i.rep j.rep).hom :=
    h _ _
  exact (eventually_all.mpr fun i => (H i).defined_id.eventually).and
    (unit.eventually_iso.and (eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (pair i j).eventually_iso))

universe u
/-- The tensor-functor assertion of EGNO 9.1.8 in simple matrix coordinates.
One number field simultaneously contains the source, target and functor
matrices after monoidal natural isomorphism. -/
theorem exists_numberField_tensorFunctor (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [MultifusionCategory k C] [MultifusionCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Linear k] (m : F.Monoidal) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧
      ∃ (P : AlgebraicTensorCoordinates k C) (Q : AlgebraicTensorCoordinates k D)
        (H : ImageFrames k F) (n : F.Monoidal),
        P.DefinedOver K ∧ Q.DefinedOver K ∧ TensorFunctorDefinedOver P Q F H n K ∧
        ∃ e : F ≅ F, Compatible (tensorator F m) (tensorator F n) e := by
  obtain ⟨P⟩ := MultifusionCategory.exists_algebraic_coordinates k C
  obtain ⟨Q⟩ := MultifusionCategory.exists_algebraic_coordinates k D
  let H : ImageFrames k F := fun i => (AlgebraicFrame.nonempty
    (IsMultifusionCategory.semisimple (k := k) (F.obj i.rep))).some
  obtain ⟨n,e,h⟩ := exists_algebraic_tensorator P Q F H m
  obtain ⟨S,hP,hQ,hF⟩ := (P.eventually_definedOver.and
    (Q.eventually_definedOver.and (eventually_tensorFunctorDefinedOver P Q F H h))).exists
  exact ⟨_,numberField_fieldOfScalars S,P,Q,H,n,hP,hQ,hF,e⟩

end CatLib.DavydovYetter
