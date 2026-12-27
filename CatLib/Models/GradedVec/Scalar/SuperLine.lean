/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Models.GradedVec.Scalar.CharacterPivotal
public import CatLib.Models.GradedVec.Scalar.Simples
public import CatLib.Models.GradedVec.Scalar.SuperModels

@[expose] public section
/-! # The odd line of the pointed model of super vector spaces -/

universe u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory groupCohomology

namespace VecG

variable (k : Type u) [CommRing k]

/-- The odd line in homogeneous coordinates. -/
abbrev fermionLine : superVec k := single k _ (Multiplicative.ofAdd 1)

/-- The braiding of the odd line of the model of super vector spaces with itself is `-𝟙`. -/
theorem braiding_single_sVec :
    (β_ (fermionLine k) (fermionLine k)).hom = -𝟙 _ := by
  refine hom_ext fun p q => ?_
  obtain ⟨⟨⟩, ⟨⟩⟩ := p
  obtain ⟨⟨⟩, ⟨⟩⟩ := q
  rw [mat_neg_apply]
  refine (mat_braiding_hom_swap (ζ := sVecCocycle k)
    (fermionLine k)
    (fermionLine k)
    PUnit.unit PUnit.unit).trans ?_
  rw [sVecCocycle_braid]
  have h : zsign k ((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))) *
      (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)))) = -1 := zsign_one k
  refine (congrArg Units.val h).trans ?_
  rw [Units.val_neg, Units.val_one]
  exact (congrArg Neg.neg (mat_id_apply_self _ _)).symm

/-- The parity involution of super vector spaces. -/
def parityMap : 𝟭 (superVec k) ⟶ 𝟭 (superVec k) where
  app X := (VecG.characterAut (parityCharacter k) X).hom
  naturality _ _ f := VecG.characterAut_hom_naturality (parityCharacter k) f

theorem mat_parityMap (X : superVec k) (i j : X.ι) :
    VecG.mat ((parityMap k).app X) i j = if i = j then (parityCharacter k (X.deg i) : k) else 0 := rfl

theorem parityMap_unit : (parityMap k).app (𝟙_ (superVec k)) = 𝟙 _ :=
  VecG.hom_ext fun i j => by
    rw [mat_parityMap, VecG.mat_id, Matrix.one_apply]
    congr 1

theorem parityMap_tensor (X Y : superVec k) :
    (parityMap k).app (X ⊗ Y) = (parityMap k).app X ⊗ₘ (parityMap k).app Y :=
  VecG.characterAut_hom_tensor (parityCharacter k) X Y

theorem parityMap_comp_self (X : superVec k) :
    (parityMap k).app X ≫ (parityMap k).app X = 𝟙 X := by
  refine (VecG.mono_comp_mono _ (VecG.Obj.DegPreserving.refl X) _ _
    (VecG.Obj.DegPreserving.refl X) _).trans ((VecG.mono_congr (fun _ => rfl) fun i => ?_).trans
      (VecG.id_eq_mono X).symm)
  exact parityCharacter_mul_self k (X.deg i)

theorem parityMap_odd : (parityMap k).app (fermionLine k) =
    -𝟙 _ := by
  refine VecG.hom_ext fun i j => ?_
  rw [mat_parityMap, VecG.mat_neg, VecG.mat_id, Matrix.neg_apply, Matrix.one_apply]
  have h1 : (parityCharacter k (.ofAdd 1) : k) = -1 := by
    rw [show parityCharacter k (.ofAdd 1) = -1 from VecG.zsign_one k, Units.val_neg, Units.val_one]
  have hij : i = j := Subsingleton.elim (α := PUnit) i j
  rw [ite_eq_left hij, ite_eq_left hij]
  exact h1

instance parityMap_isMonoidal : NatTrans.IsMonoidal (parityMap k) where
  unit := (Category.id_comp _).trans (parityMap_unit k)
  tensor X Y := (Category.id_comp _).trans ((parityMap_tensor k X Y).trans
    (Category.comp_id _).symm)

section Field

variable (K : Type u) [Field K]

/-- Two odd lines tensor to the trivial line. -/
theorem nonempty_fermionLine_tensor_iso_unit :
    Nonempty (fermionLine K ⊗ fermionLine K ≅ 𝟙_ (superVec K)) :=
  nonempty_single_tensor_single_iso (k := K)
    (ω := AbelianThreeCocycle.associator (sVecCocycle K))
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)

/-- A simple super vector space is the unit object or the odd line. -/
theorem iso_unit_or_fermionLine_of_simple {k : Type u} [Field k] (X : superVec k) [Simple X] :
    Nonempty (X ≅ 𝟙_ (superVec k)) ∨ Nonempty (X ≅ fermionLine k) := by
  obtain ⟨g, hg⟩ := (simpleClassEquiv k
    (AbelianThreeCocycle.associator (sVecCocycle k))).surjective (SimpleClass.of X)
  obtain ⟨e⟩ := (SimpleClass.of_eq_iff).1 ((simpleClassEquiv_apply k _ g) ▸ hg)
  rcases SuperVectorSpaces.eq_one_or_generator.{0} ⟨g⟩ with h | h
  · obtain rfl : g = 1 := congrArg ULift.down h
    exact Or.inl ⟨e.symm⟩
  · obtain rfl : g = Multiplicative.ofAdd 1 := congrArg ULift.down h
    exact Or.inr ⟨e.symm⟩

end Field

end VecG

end CatLib.TensorCategory
