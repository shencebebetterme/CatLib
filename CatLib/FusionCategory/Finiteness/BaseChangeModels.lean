/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:38:29 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.BraidedComparison
public import CatLib.FusionCategory.Finiteness.CountableForm
public import CatLib.FusionCategory.Finiteness.PointedRank
public import CatLib.FusionCategory.Resize

/-!
# Models of braided change of scalars

Compare categories across unrelated universes via semilinear tensor
functors. Reindexing by a field isomorphism and changing the size of a
category are both instances. The simple labels and comparison of fusion
tables follow from the dimensions of morphism spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedBaseChange
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1200000
universe u
variable {K L M B C D : Type*} [Field K] [Field L] [Field M]
    [Category* B] [Category* C] [Category* D]
    [BraidedFusionCategory K B] [BraidedFusionCategory L C] [BraidedFusionCategory M D]

def trans (a : BraidedBaseChange K L B C) (b : BraidedBaseChange L M C D) :
    BraidedBaseChange K M B D where
  field := b.field.comp a.field
  F := a.F ⋙ b.F
  map_smul r f := by
    simp only [Functor.comp_map, a.map_smul, b.map_smul, RingHom.comp_apply]
  finrank X Y := (a.finrank X Y).trans (b.finrank _ _)

def ofEquiv {E : Type*} [Category* E] [BraidedFusionCategory K E]
    (e : LinearBraidedEquivalence K B E) : BraidedBaseChange K K B E where
  field := RingHom.id K
  F := e.equiv.functor
  map_smul _ _ := Functor.map_smul _ _ _
  finrank X Y := (LinearEquiv.ofBijective (e.equiv.functor.mapLinearMap K)
    (e.equiv.fullyFaithfulFunctor.map_bijective X Y)).finrank_eq

private theorem compHom_finrank {V : Type*} [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (e : K ≃+* L) :
    letI := Module.compHom V e.toRingHom
    Module.finrank K V = Module.finrank L V := by
  let := Module.compHom V e.toRingHom
  let b := (Module.finBasis L V).mapCoeffs e.symm (fun a x => by
    change e (e.symm a) • x = a • x
    rw [e.apply_symm_apply])
  simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b

/-- Scalar restriction along a ring equivalence, in either direction. -/
theorem reindex (e : K ≃+* L) (C : Type*) [Category* C] [BraidedFusionCategory L C] :
    letI := FusionCategory.reindexField L C e
    letI := BraidedFusionCategory.ofExisting K C
    (∃ a : BraidedBaseChange K L C C, a.field = e.toRingHom) ∧
    (∃ a : BraidedBaseChange L K C C, a.field = e.symm.toRingHom) := by
  let := FusionCategory.reindexField L C e
  let := BraidedFusionCategory.ofExisting K C
  constructor
  · exact ⟨{ field := e.toRingHom, F := 𝟭 C, map_smul := fun _ _ => rfl,
             finrank := fun X Y => compHom_finrank (V:=X ⟶ Y) e },rfl⟩
  · refine ⟨{ field := e.symm.toRingHom, F := 𝟭 C, map_smul := ?_,
              finrank := fun X Y => (compHom_finrank (V:=X ⟶ Y) e).symm },rfl⟩
    intro X Y r f
    change r • f = e (e.symm r) • f
    rw [e.apply_symm_apply]

/-- Resize a braided fusion category to the universes of the field. -/
theorem exists_model (k : Type u) [Field k] (C : Type*) [Category* C] [BraidedFusionCategory k C] :
    ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : BraidedFusionCategory k D),
      Nonempty (LinearBraidedEquivalence k D C) := by
  obtain ⟨D,cat,fus,e,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model k C
  let := e.inverseMonoidal
  obtain ⟨b,⟨br⟩⟩ := exists_braidingChoice e.inverse
  let := BraidedFusionCategory.ofExisting k D
  let := Functor.additive_of_preserves_binary_products e.inverse
  exact ⟨D,cat,inferInstance,⟨{
    equiv := e.symm, braided := br, additive := inferInstanceAs e.inverse.Additive,
    linear := Equivalence.inverseLinear (R := k) e }⟩⟩

variable [IsAlgClosed K] [IsAlgClosed L] (a : BraidedBaseChange K L B C)

theorem simple_iff (X : B) : Simple X ↔ Simple (a.F.obj X) := by
  constructor
  · intro h
    exact (IsMultifusionCategory.semisimple (k := L) _).simple_of_end_finrank_one L
      ((a.finrank _ _).symm.trans (finrank_endomorphism_simple_eq_one K X))
  · intro h
    exact (IsMultifusionCategory.semisimple (k := K) _).simple_of_end_finrank_one K
      ((a.finrank _ _).trans (finrank_endomorphism_simple_eq_one L _))

def label (i : SimpleClass B) : SimpleClass C := by
  let := (a.simple_iff i.rep).mp inferInstance
  exact SimpleClass.of (a.F.obj i.rep)

def repIso (i : SimpleClass B) : (a.label i).rep ≅ a.F.obj i.rep := by
  let := (a.simple_iff i.rep).mp inferInstance
  exact SimpleClass.repOfIso _

def labels : SimpleClass B ≃ SimpleClass C := by
  refine Equiv.ofBijective a.label ⟨?_,?_⟩
  · intro i j eq
    have h := (a.finrank i.rep j.rep).trans
      (Linear.homCongr L (a.repIso i).symm (a.repIso j).symm).finrank_eq
    by_contra ne
    simp [simpleClass_hom_finrank,ne,eq] at h
  · intro j
    let X := a.F.objPreimage j.rep
    let e : a.F.obj X ≅ j.rep := a.F.objObjPreimageIso _
    let := (a.simple_iff X).mpr (Simple.of_iso e)
    refine ⟨SimpleClass.of X,?_⟩
    exact (a.label _).of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr
      ⟨a.repIso _ ≪≫ a.F.mapIso (SimpleClass.repOfIso X) ≪≫ e⟩).trans j.of_rep)

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {E : Type 1}
    [Category.{0} E] [BraidedFusionCategory k E]

/-- When the source is a small model, it is itself a common braided form. -/
def common (b : BraidedBaseChange k L E C) : CommonBraidedForm k L E C where
  K := k
  B := E
  left := ofEquiv .refl
  right := b
  labels := b.labels
  lift := SimpleClass.rep
  leftIso _ := Iso.refl _
  rightIso := b.repIso

def commonSymm (b : BraidedBaseChange k L E C) : CommonBraidedForm L k C E where
  K := k
  B := E
  left := b
  right := ofEquiv .refl
  labels := b.labels.symm
  lift i := (b.labels.symm i).rep
  leftIso i := eqToIso (congrArg SimpleClass.rep (b.labels.apply_symm_apply i).symm) ≪≫ b.repIso _
  rightIso _ := Iso.refl _

end CatLib.BraidedBaseChange
