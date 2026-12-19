/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:24:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemCharts
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # The unit of an unnormalized crossed system -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData
open CategoryTheory MonoidalCategory OrthogonalSum Category
open scoped Classical Prod
set_option maxHeartbeats 800000
variable {k G D : Type*} [Field k] [Group G] [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (S : LinearData k G D)
set_option backward.isDefEq.respectTransparency false

instance translation_equivalence (g h : G) : (S.data.R g h).IsEquivalence := by
  let := S.data.equiv g
  let := (S.data.inv g h).isEquivalence_tensorRight
  exact inferInstanceAs (S.data.twist g ⋙ tensorRight (S.data.factor g h)).IsEquivalence

def unitObj : D := (S.data.R 1 1).objPreimage (𝟙_ D)

def contraction : (S.data.R 1 1).obj S.unitObj ≅ 𝟙_ D :=
  (S.data.R 1 1).objObjPreimageIso _

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem unit_invertible : IsTensorInvertible S.unitObj := by
  let := (S.data.core 1).toMonoidal
  let := S.data.equiv 1
  apply (isTensorInvertible_map_iff (S.data.twist 1) S.unitObj).mp
  let := (S.data.inv 1 1).isEquivalence_tensorRight
  obtain ⟨W,⟨a⟩,⟨b⟩⟩ := S.data.inv 1 1
  have u : IsTensorInvertible W := ⟨_,⟨b⟩,⟨a⟩⟩
  exact u.of_iso ((tensorRight (S.data.factor 1 1)).preimageIso (b ≪≫ S.contraction.symm))

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem translated_inv (g h : G) {X : D} (hx : IsTensorInvertible X) :
    IsTensorInvertible ((S.data.R g h).obj X) := by
  let := (S.data.core g).toMonoidal
  exact (hx.map (S.data.twist g)).tensor (S.data.inv g h)

def unit : S.Pairs := (S.tag 1).obj S.unitObj

def contractionIso : S.reassoc.tensor S.unit S.unit ≅ S.unit :=
  S.tagIso (one_mul 1) (whiskerLeftIso S.unitObj S.contraction ≪≫ ρ_ _)

def by_degree (F : S.Pairs ⥤ S.Pairs)
    (inj : ∀ X Y, (F.obj X).degree = (F.obj Y).degree → X.degree = Y.degree)
    (ff : ∀ g, (S.tag g ⋙ F).FullyFaithful) : F.FullyFaithful := by
  let full : F.Full := ⟨by
    rintro ⟨g,X⟩ ⟨h,Y⟩ f
    by_cases e : g = h
    · subst h
      exact ⟨(S.tag g).map ((ff g).preimage f),(ff g).map_preimage f⟩
    · have ne := mt (inj ⟨g,X⟩ ⟨h,Y⟩) e
      exact ⟨0,(orthogonal _ ne).trans (orthogonal f ne).symm⟩⟩
  let faith : F.Faithful := ⟨by
    rintro ⟨g,X⟩ ⟨h,Y⟩ f r a
    by_cases e : g = h
    · subst h
      obtain ⟨f,rfl⟩ := (S.tag g).map_surjective (X := X) (Y := Y) f
      obtain ⟨r,rfl⟩ := (S.tag g).map_surjective (X := X) (Y := Y) r
      exact congrArg (S.tag g).map ((ff g).map_injective (f := f) (g := r) a)
    · exact (orthogonal f e).trans (orthogonal r e).symm⟩
  exact Functor.FullyFaithful.ofFullyFaithful _

theorem left_slice (g h : G) (X : D) :
    S.tag h ⋙ S.reassoc.tensorLeft ((S.tag g).obj X) =
      S.data.R g h ⋙ tensorLeft X ⋙ S.tag (g*h) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro Y Z f
  change S.products.map ((S.tag g).map (𝟙 X)) ((S.tag h).map f) = _
  rw [S.products_map]
  simp [mulMap]

theorem right_slice (g h : G) (Y : D) :
    S.tag g ⋙ S.reassoc.tensorRight ((S.tag h).obj Y) =
      tensorRight ((S.data.R g h).obj Y) ⋙ S.tag (g*h) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Z f
  change S.products.map ((S.tag g).map f) ((S.tag h).map (𝟙 Y)) = _
  rw [S.products_map]
  simp [mulMap]


def left_fullyFaithful (g : G) {X : D} (h : IsTensorInvertible X) :
    (S.reassoc.tensorLeft ((S.tag g).obj X)).FullyFaithful := by
  apply S.by_degree _ (fun _ _ => mul_left_cancel (a := g))
  intro i
  rw [S.left_slice]
  let := h.isEquivalence_tensorLeft
  exact Functor.FullyFaithful.ofFullyFaithful _

def right_fullyFaithful (g : G) {X : D} (h : IsTensorInvertible X) :
    (S.reassoc.tensorRight ((S.tag g).obj X)).FullyFaithful := by
  apply S.by_degree _ (fun _ _ => mul_right_cancel (b := g))
  intro i
  rw [S.right_slice]
  let := (S.translated_inv i g h).isEquivalence_tensorRight
  exact Functor.FullyFaithful.ofFullyFaithful _

/-- The homogeneous category of the crossed product, including the recovered unit. -/
@[instance_reducible] def monoidal : MonoidalCategory S.Pairs :=
  S.reassoc.monoidalOfUnit S.iso S.pentagon S.contractionIso
    (S.left_fullyFaithful 1 S.unit_invertible)
    (S.right_fullyFaithful 1 S.unit_invertible)

end CatLib.CrossedSystem.LinearData
