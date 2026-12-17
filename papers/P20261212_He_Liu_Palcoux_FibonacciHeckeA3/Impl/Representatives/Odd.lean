/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Representatives.Induced

/-! # The rank-four inducing algebra for the adjacent parabolic

On the six-simple side of the 2D2 subfactor the dual canonical
object is the unit plus the simple of dimension `2 + √5`. See
[Grossman, §4](https://arxiv.org/abs/1612.07185). We identify this object inside either adjacent
parabolic and prove uniqueness of its separable algebra structure
by applying the mixed Gram argument after inclusion.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory Limits Actions Representatives
open scoped goldenRatio Classical CatLib.SerreSubcategory
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {C : Type} [Category.{0} C] [FusionCategory ℂ C] (H : HeckeRules C)

/-- The rank-four induction from the specified adjacent parabolic.
The carrier determines the inducing algebra up to algebra isomorphism. -/
def OddRepresentative (p : Pair) (x : TensorClass.{0} ℂ) : Prop :=
  let := SimpleClass.fintype ℂ C
  ∃ (E : ClosedSimpleClasses ℂ C) (A : Mon E.Category) (j : Fin 24),
    (∀ i, E.mem (H.e i) ↔ i ∈ p.labels) ∧ E.mem (H.e j) ∧
    (∀ i, E.mem (H.e i) → (fusionFPDim ℂ (H.e i).rep = 2 + Real.sqrt 5 ↔ i = j)) ∧
    IsSeparableAlgebraObject A.X ∧ Module.finrank ℂ (𝟙_ E.Category ⟶ A.X) = 1 ∧
    Nonempty ((E.property.ι.mapMon.obj A).X ≅ (𝟙_ C) ⊞ (H.e j).rep) ∧
    Nat.card (SimpleClass (RightModules A.X)) = 4 ∧
    (∀ B : Mon E.Category, IsSeparableAlgebraObject B.X →
      Nonempty ((E.property.ι.mapMon.obj B).X ≅ (𝟙_ C) ⊞ (H.e j).rep) → Nonempty (A ≅ B)) ∧
    BimoduleRepresentative (E.property.ι.mapMon.obj A) x

namespace InducedRepresentative

private theorem dim_three : φ^3 = 2 + Real.sqrt 5 := by
  have h : 2 * φ = 1 + Real.sqrt 5 := by unfold Real.goldenRatio; ring
  linear_combination (φ + 1) * Real.goldenRatio_sq + h

theorem odd {p : Pair} {t : Model} {x : TensorClass.{0} ℂ}
    (a : InducedRepresentative H p 4 t x) (j : Fin 24) (hj : j ∈ p.labels)
    (word_length : ∀ i, i ∈ p.labels → ((word i).length = 3 ↔ i = j))
    (rank : t.rank = 16)
    (profile : ∀ i, t.profile i = (if i = 0 then 1 else 0) + (if i = j then 1 else 0)) :
    OddRepresentative H p x := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨E,A,mem,sep,conn,num,mult,rep⟩ := a
  let W := (𝟙_ C) ⊞ (H.e j).rep
  have supp : GoldenRatio.HasMultiplicities H.e t.profile W := by
    intro i
    let u : (H.e 0).rep ≅ 𝟙_ C :=
      eqToIso (congrArg SimpleClass.rep H.unit) ≪≫ fusionUnitClassRepIso ℂ
    have add := (homToBiconeEquiv ℂ (BinaryBiproduct.bicone (𝟙_ C) (H.e j).rep)
      biprod.total (H.e i).rep).finrank_eq.trans (Module.finrank_prod ..)
    rw [profile,add,← (Linear.homCongr ℂ (Iso.refl (H.e i).rep) u).finrank_eq,
      simpleClass_hom_finrank,simpleClass_hom_finrank]
    simp
  refine ⟨E,A,j,mem,(mem j).mpr hj,?_,sep,conn,?_,num,?_,rep⟩
  · intro i hi
    rw [hecke_dimensions ℂ H.e H.unit H.fusion,← dim_three,
      (pow_right_strictMono₀ Real.one_lt_goldenRatio).injective.eq_iff]
    exact word_length i ((mem i).mp hi)
  · refine ⟨(IsMultifusionCategory.semisimple (k := ℂ) (E.property.ι.mapMon.obj A).X).isoOfHomDimensions
      ℂ (IsMultifusionCategory.semisimple (k := ℂ) W) ?_⟩
    intro i
    obtain ⟨k,rfl⟩ := H.e.surjective i
    exact (mult k).trans (supp k).symm
  · rintro B sb ⟨f⟩
    have mb : GoldenRatio.HasMultiplicities H.e t.profile (E.property.ι.mapMon.obj B).X :=
      fun i => (Linear.homCongr ℂ (Iso.refl (H.e i).rep) f).finrank_eq.trans (supp i)
    obtain ⟨e⟩ := t.algebra_iso_sixteen H.e H.unit H.sd H.fusion rank
      (E.property.ι.mapMon.obj A) (E.property.ι.mapMon.obj B)
      (sep.map E.property.ι A.X) (sb.map E.property.ι B.X) mult mb
    exact ⟨E.property.fullyFaithfulι.mapMon.preimageIso e⟩

end InducedRepresentative
end CatLib.MoritaClassification
