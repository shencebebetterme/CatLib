/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleClassFunctor
public import CatLib.CategoryTheory.Monoidal.InversePairing
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Algebra.Basic
public import CatLib.TwoCategory.StateSum.FusionCategory
public import CatLib.Modular.MuegerCriterion
public import CatLib.Modular.Integrality
public import CatLib.Modular.Balancing
public import CatLib.FusionRing.RegularTrace
public import CatLib.FusionRing.RealCharacter
public import CatLib.TensorCategory.Center.Semisimple.Induction.UnitColumn
public import CatLib.TensorCategory.Center.Semisimple.RankBound
public import CatLib.Modular.CentralizingCharacter
public import CatLib.FusionCategory.ModularExtension.TransparentFermion

@[expose] public section
attribute [local instance] CatLib.AdmitsFusion.ofExisting
open CatLib
/-!
# An odd simple object of the centre, almost fixed by duality

Let the transparent simple objects of a ribbon fusion category with positive dimensions be the
unit and a fermion `f`. A character of the fusion ring fixed by duality and `-1` at `f` is the
restriction of a row of the S-matrix of the centre to both copies of the category. Its simple
object is moved by `f`, braids twice with `f` by `-1`, and its dual is itself or its product
with `f`.
-/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory.IsFermion

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [RibbonCategory B] [IsFusionCategory ℂ B] {f : B}
  (hpos : HasPositiveDimensions B) (hf : IsFermion f) (hc : muegerCentre B f)

include hpos hf hc

/-- A transparent fermion gives a character of the fusion rules fixed by duality, `-1` at the
fermion, whose squares do not sum to zero. -/
theorem exists_character [Finite (SimpleClass B)] [Simple f] :
    ∃ χ : SimpleClass B → ℂ,
      (∀ Z Y : SimpleClass B, χ Z * χ Y =
        ∑ W, (LocallyFinite.multiplicity ℂ (Z.rep ⊗ Y.rep) W : ℂ) * χ W) ∧
      (∀ Y, χ (SimpleClass.dual ℂ Y) = χ Y) ∧
      χ (SimpleClass.unit B ℂ) = 1 ∧ χ (SimpleClass.of f) = -1 ∧ ∑ Z, χ Z * χ Z ≠ 0 := by
  classical
  let _ : CommRing (GrothendieckRing B) :=
    { (inferInstance : Ring (GrothendieckRing B)) with mul_comm := GrothendieckRing.mul_comm_of_braided }
  let b := GrothendieckRing.compositionBasis (C := B) ℂ
  obtain ⟨r⟩ := SimpleClass.rep_iso f
  let π : SimpleClass B → SimpleClass B := fun i =>
    haveI := hf.isInvertibleObject.simple_tensor_right i.rep
    SimpleClass.of (i.rep ⊗ f)
  have hg : b (SimpleClass.of f) * b (SimpleClass.of f) = 1 := by
    rw [show b (SimpleClass.of f) = GrothendieckRing.of f from
      (GrothendieckRing.compositionBasis_apply ℂ _).trans (GrothendieckRing.of_iso r),
      ← GrothendieckRing.of_tensor, GrothendieckRing.of_iso hf.tensor_self.some, GrothendieckRing.of_unit]
  have hπ : ∀ i, b (SimpleClass.of f) * b i = b (π i) := fun i => by
    have := hf.isInvertibleObject.simple_tensor_right i.rep
    rw [mul_comm]
    change GrothendieckRing.compositionBasis ℂ i * GrothendieckRing.compositionBasis ℂ _ =
      GrothendieckRing.compositionBasis ℂ (SimpleClass.of (i.rep ⊗ f))
    simp only [GrothendieckRing.compositionBasis_apply, GrothendieckRing.of_iso r,
      ← GrothendieckRing.of_tensor, GrothendieckRing.of_iso (SimpleClass.repOfIso (i.rep ⊗ f))]
  have hne : ∀ i, π i ≠ SimpleClass.dual ℂ i := fun i h => by
    have := hf.isInvertibleObject.simple_tensor_right i.rep
    obtain ⟨a⟩ := (SimpleClass.dual_eq_iff ℂ i _).1 h.symm
    have := simple_rightDual_of_simple ℂ i.rep
    exact hf.isEmpty_tensor_iso_of_twistScalar_eq hpos hc i.rep _ (twistScalar_rightDual i.rep)
      ⟨(SimpleClass.rep_iso (i.rep ⊗ f)).some.symm ≪≫ a.symm⟩
  obtain ⟨χ, hχe, hdual, hsum⟩ := BasedRingData.exists_ringHom_eq_neg_one (k := ℂ)
    (GrothendieckRing.semisimpleBasedRingData ℂ (IsMultifusionCategory.semisimple (k := ℂ) (C := B))) basis_unitClass_eq_one hg hπ hne
  exact ⟨fun Z => χ (b Z), fun Z Y => by
    rw [← map_mul, basis_mul_basis_eq_sum, map_sum]
    simp [b], hdual,
    by dsimp only [b]; rw [basis_unitClass_eq_one, map_one], hχe, hsum⟩

/-- When the unit and the fermion are the only transparent simple objects, some simple object of
the centre braids twice with the fermion by `-1`, is moved by it, and has itself or its product
with the fermion as dual. -/
theorem exists_odd_selfDual_center
    (hB : ∀ s : B, Simple s → muegerCentre B s →
      Nonempty (s ≅ 𝟙_ B) ∨ Nonempty (s ≅ f)) :
    ∃ x : DrinfeldCenter B, Simple x ∧
      (β_ x ((DrinfeldCenter.ofBraided B).obj f)).hom ≫
          (β_ ((DrinfeldCenter.ofBraided B).obj f) x).hom =
        -𝟙 (x ⊗ (DrinfeldCenter.ofBraided B).obj f) ∧
      ¬ Nonempty (x ⊗ (DrinfeldCenter.ofBraided B).obj f ≅ x) ∧
      (Nonempty (xᘁ ≅ x) ∨ Nonempty (xᘁ ≅ x ⊗ (DrinfeldCenter.ofBraided B).obj f)) := by
  classical
  have : Finite (SimpleClass B) := FiniteAbelianCategory.finite_simples (k := ℂ)
  have := hf.simple
  let P : PivotalStructure B := RibbonCategory.pivotalCategory
  have : TraceSpherical B := RibbonCategory.isSpherical
  have hdim : globalDim ℂ B ≠ 0 := globalDim_ne_zero_of_charZero ℂ
  have hZ := DrinfeldCenter.isFusionCategory_of_globalDim_ne_zero (k := ℂ) (C := B) hdim
  have := FiniteAbelianCategory.finite_simples (C := DrinfeldCenter B) ℂ
  have := IsMultifusionCategory.schur ℂ (C := B)
  have := IsMultifusionCategory.schur ℂ (C := DrinfeldCenter B)
  have h := isNondegenerateSpherical_of_isFusionCategory ℂ (C := B)
  let R := DrinfeldCenter.ribbonCategory h
  let PZ : PivotalStructure (DrinfeldCenter B) := RibbonCategory.pivotalCategory
  have : TraceSpherical (DrinfeldCenter B) := RibbonCategory.isSpherical
  have hP : PZ = _ := DrinfeldCenter.ribbonCategory_pivotalCategory h
  have hne : globalDim ℂ (DrinfeldCenter B) ≠ 0 := by
    rw [DrinfeldCenter.globalDim_eq_sq]; exact pow_ne_zero 2 hdim
  have hS : IsUnit (sMatrix ℂ (DrinfeldCenter B)) :=
    (isUnit_sMatrix_iff ℂ).2 ⟨by rwa [← globalDim_eq_sum_qdim_sq],
      DrinfeldCenter.hasTrivialMuegerCentre (k := ℂ)⟩
  have hq : ∀ Z : DrinfeldCenter B, qdim ℂ Z = qdim ℂ Z.1 := fun Z => by
    refine Eq.trans ?_ (DrinfeldCenter.qdim_center (k := ℂ) Z)
    rw [hP]
  let F := DrinfeldCenter.ofBraided B
  let G := DrinfeldCenter.ofBraidedInv B
  have : F.Additive := ⟨fun {_ _ _ _} => DrinfeldCenter.hom_ext rfl⟩
  have : G.Additive := ⟨fun {_ _ _ _} => DrinfeldCenter.hom_ext rfl⟩
  have : F.Linear ℂ := ⟨fun _ _ => DrinfeldCenter.hom_ext rfl⟩
  have : G.Linear ℂ := ⟨fun _ _ => DrinfeldCenter.hom_ext rfl⟩
  have : G.Full := ⟨fun g => ⟨g.f, DrinfeldCenter.hom_ext rfl⟩⟩
  have : G.Faithful := ⟨fun hg => congrArg (fun t => t.f) hg⟩
  set e := SimpleClass.of f
  obtain ⟨r⟩ := SimpleClass.rep_iso f
  have hbr : ∀ U, (β_ f U).hom = (β_ U f).inv := fun U =>
    (Iso.comp_hom_eq_id _).1 (muegerCentre_iff.1 hc U)
  let J : F.obj f ≅ G.obj f := @Center.isoMk B _ _ (F.obj f) (G.obj f)
    ⟨𝟙 f, fun U => by
      change 𝟙 f ▷ U ≫ (β_ U f).inv = (β_ f U).hom ≫ U ◁ 𝟙 f
      simp [hbr]⟩ (IsIso.id f)
  have := SimpleClass.simple_obj_of_full ℂ F e.rep
  have := SimpleClass.simple_obj_of_full ℂ G e.rep
  have he : SimpleClass.mapOfFull ℂ F e = SimpleClass.mapOfFull ℂ G e :=
    SimpleClass.of_eq_iff.2 ⟨F.mapIso r ≪≫ J ≪≫ G.mapIso r.symm⟩
  let a : (SimpleClass.mapOfFull ℂ F e).rep ≅ F.obj f :=
    (SimpleClass.repMapOfFullIso ℂ F e) ≪≫ F.mapIso r
  let t : F.obj f ⊗ F.obj f ≅ 𝟙_ (DrinfeldCenter B) :=
    Functor.Monoidal.μIso F f f ≪≫ F.mapIso hf.tensor_self.some ≪≫
      (Functor.Monoidal.εIso F).symm
  have hinv : IsTensorInvertible (SimpleClass.mapOfFull ℂ F e).rep :=
    ⟨_, ⟨(a ⊗ᵢ a) ≪≫ t⟩, ⟨(a ⊗ᵢ a) ≪≫ t⟩⟩
  have heu : e ≠ SimpleClass.unit B ℂ := fun h => hf.not_nonempty_iso_unit hpos
    ⟨r.symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫
      (nonempty_unitClass_iso (k := ℂ)).some⟩
  have hFG : ∀ X Y : SimpleClass B, Nonempty (F.obj X.rep ≅ G.obj Y.rep) →
      X = Y ∧ muegerCentre B X.rep := fun X Y ⟨i⟩ =>
    ⟨SimpleClass.eq_of_iso ((DrinfeldCenter.forget B).mapIso i),
      DrinfeldCenter.muegerCentre_of_iso_ofBraidedInv i⟩
  have hshare : ∀ s ∈ sharedClasses (k := ℂ) F G, s = SimpleClass.unit B ℂ ∨ s = e :=
      fun s hs => by
    simp only [sharedClasses, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hmem := (hFG s s ⟨(SimpleClass.repMapOfFullIso ℂ F s).symm ≪≫
      eqToIso (congrArg SimpleClass.rep hs) ≪≫ (SimpleClass.repMapOfFullIso ℂ G s)⟩).2
    rcases hB s.rep inferInstance hmem with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · exact .inl (SimpleClass.eq_of_iso (i ≪≫ (nonempty_unitClass_iso (k := ℂ)).some.symm))
    · exact .inr (SimpleClass.eq_of_iso (i ≪≫ r.symm))
  have hfree : ∀ X, LocallyFinite.multiplicity ℂ ((SimpleClass.dual ℂ X).rep ⊗ X.rep) e = 0 :=
      fun X => by
    have := hf.isInvertibleObject.simple_tensor_right X.rep
    rw [multiplicity_dualClass_tensor, LocallyFinite.multiplicity_congr ℂ (whiskerLeftIso X.rep r),
      LocallyFinite.multiplicity_simple, if_neg]
    exact fun hX => hf.isEmpty_tensor_iso hpos hc X.rep
      ⟨(SimpleClass.rep_iso _).some.symm ≪≫ eqToIso (congrArg SimpleClass.rep hX)⟩
  obtain ⟨χ, hχ, hdual, hχ1, hχe, hsum⟩ := hf.exists_character hpos hc
  obtain ⟨x, hxF, -, hfix, hxdual⟩ := exists_restrictsTo_free F G hχ hdual (fun X => hq _)
    (fun X => hq _) hS DrinfeldCenter.globalDim_eq_sq
    (fun X Y => DrinfeldCenter.hom_ext (β_ X Y).hom_inv_id) hFG he heu hshare hχ1 hχe hsum hfree
    hinv (fun z => LocallyFinite.multiplicity ℂ z.rep.1 (SimpleClass.unit B ℂ))
    (fun y => by
      have hL := DrinfeldCenter.sum_multiplicity_unit_mul_hopfLinkScalar (k := ℂ) y
      rw [← hP] at hL
      refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) hL
      rw [sMatrix_comm]
      rfl)
    (fun X Y => by
      rw [← DrinfeldCenter.multiplicity_fst_eq_sum]
      exact congrFun (LocallyFinite.multiplicity_congr ℂ ((DrinfeldCenter.forget B).mapIso
        ((SimpleClass.repMapOfFullIso ℂ F X) ⊗ᵢ
          (SimpleClass.repMapOfFullIso ℂ G Y)))) _)
  have hE : IsTensorInvertible (F.obj f) := ⟨_, ⟨t⟩, ⟨t⟩⟩
  have := hE.simple_tensor_right x.rep
  have hsimple : ∀ z, LocallyFinite.multiplicity ℂ (x.rep ⊗ (SimpleClass.mapOfFull ℂ F e).rep) z =
      if SimpleClass.of (x.rep ⊗ F.obj f) = z then 1 else 0 := fun z => by
    rw [LocallyFinite.multiplicity_congr ℂ (whiskerLeftIso x.rep a), LocallyFinite.multiplicity_simple]
  refine ⟨x.rep, inferInstance, ?_, ?_, ?_⟩
  · have hd : qdim ℂ (x.rep ⊗ F.obj f) = qdim ℂ x.rep := by
      rw [qdim_tensor, hq (F.obj f), show (F.obj f).1 = f from rfl, hf.qdim_eq_one hpos, mul_one]
    refine (monodromy_eq_smul (k := ℂ) x.rep (F.obj f) (c := -1) ?_ ?_).trans (neg_one_smul _ _)
    · rw [hd]; exact qdim_simple_ne_zero x.rep
    · rw [hopfLinkScalar_congr (Iso.refl x.rep) a.symm, hd, ← hχe, mul_comm]
      exact hxF e
  · rintro ⟨i⟩
    rw [hsimple, if_pos ((SimpleClass.of_eq_iff.2 ⟨i⟩).trans (SimpleClass.of_rep x))] at hfix
    exact one_ne_zero hfix
  · refine hxdual.imp (fun h => (SimpleClass.dual_eq_iff ℂ x x).1 h) fun h => ?_
    rw [hsimple] at h
    obtain ⟨b⟩ := (SimpleClass.dual_eq_iff ℂ x _).1
      (of_not_not fun hn => h (if_neg fun h' => hn h'.symm))
    exact ⟨b ≪≫ (SimpleClass.rep_iso _).some⟩

end CatLib.FusionCategory.IsFermion
