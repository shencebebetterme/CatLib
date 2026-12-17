/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:45:48 +08:00
-/
module

public import CatLib.TensorCategory.Center.Factorizable
public import CatLib.FusionCategory.NonsphericalNondegeneracy

/-! # Factorizability and the Müger center of a braided fusion category (EGNO 8.20.12) -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C] [BraidedFusionCategory k C]
variable {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
  (T : DeligneTensorProduct.{u,u+1} k C C P)

/-- Reflecting the isomorphism between the two lifts of a transparent simple in the
Deligne product identifies its label with the unit label. Full faithfulness suffices. -/
theorem muger_of_fullyFaithful_centerLift (ff : (centerLift k C T).FullyFaithful) : IsMugerNondegenerate C := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [isMugerNondegenerate_iff_centralizer_top k]
  apply le_antisymm _ (ClosedSimpleClasses.trivial_le _)
  intro i hi
  change i = fusionUnitClass k
  let c := DeligneTensorProduct.labelEquiv k C
  let ss := IsMultifusionCategory.semisimple (C := C) k
  let sc := split_of_isAlgClosed C k
  let b := DeligneTensorProduct.simpleEquiv c c sc sc ss ss T
  let label := c.symm i
  let unit := c.symm (fusionUnitClass k)
  let X := i.rep
  let pos := Center.ofBraided C
  let neg := reverseBraided (A := C)
  let between : pos.obj X ≅ neg.obj X :=
    (RelativeCenter.equivIdentity C).fullyFaithfulFunctor.preimageIso
      (RelativeCenter.sectionIso (𝟭 C) X (fun U => hi U (fun _ _ => True.intro)))
  let across := ff.preimageIso ((centerLiftPositive k C T).app X ≪≫ between ≪≫ ((centerLiftNegative k C T).app X).symm)
  let x : (c label).rep ≅ X := eqToIso (congrArg SimpleClass.rep (c.apply_symm_apply i))
  let one : (c unit).rep ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep (c.apply_symm_apply _)) ≪≫ fusionUnitClassRepIso k
  let posRep := DeligneTensorProduct.simpleEquivRepIso c c sc sc ss ss T (label,unit) ≪≫ T.tensor.obj.mapIso (x.prod one)
  let negRep := DeligneTensorProduct.simpleEquivRepIso c c sc sc ss ss T (unit,label) ≪≫ T.tensor.obj.mapIso (one.prod x)
  have rep : (b (label,unit)).rep ≅ (b (unit,label)).rep := posRep ≪≫ across ≪≫ negRep.symm
  have eq : b (label,unit) = b (unit,label) := by simpa using SimpleClass.of_eq_iff.mpr ⟨rep⟩
  exact c.symm.injective (congrArg Prod.fst (b.injective eq))

/-- The factorization functor is the canonical extension of the positive and negative
lifts to the given Deligne model. -/
theorem isFactorizable_iff_muger [CharZero k] : IsFactorizable k C T ↔ IsMugerNondegenerate C := by
  constructor
  · intro h
    let : (centerLift k C T).IsEquivalence := h
    exact muger_of_fullyFaithful_centerLift k C T (centerLift k C T).asEquivalence.fullyFaithfulFunctor
  · intro nd
    apply (isFactorizable_iff_exists_equivalence k C T).mpr
    exact ⟨deligneFactorization k T nd, (T.lift (pairBilinear k)).property.2,
      ⟨deligneFactorizationIso k T nd⟩⟩

end CatLib.FusionCenter
