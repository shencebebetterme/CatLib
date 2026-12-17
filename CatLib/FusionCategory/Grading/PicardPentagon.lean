/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:57:04 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardFourfold

/-! # Scalar pentagon defect from balanced bimodule comparisons

Each invertible bimodule has scalar module endomorphisms of its identity
functor. The pentagon loop descends to exactly such an endomorphism by
the balancing and outer-action squares of the reassociation. Its value
on one nonzero fourfold product shows that the scalar is a unit. This
produces `ω : G → G → G → G → kˣ` without any chosen module-functor
presentation of the pentagon or an algebraic closure assumption.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§8.5, on the fourth obstruction.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory Limits OrthogonalSum
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B)

variable {P} {a : P.Reassociation} (ha : P.CompatibleReassociation a)

namespace CompatibleReassociation
include ha

/-- One unit scalar acts on the pentagon loop at all pure tensors of
the specified four degrees, including tuples with a zero factor. -/
theorem loop_scalar (g h l r : G) :
    ∃ t : kˣ, ∀ i : P.Four g h l r, P.wordLoop a i = t • 𝟙 ((P.fourGenerators g h l r).obj i) := by
  obtain ⟨s,hs⟩ := (P.fourGenerators_isDense g h l r).end_scalar (P.hasInverse _)
    (P.wordLoop a) ha.wordLoop_naturality ha.wordLoop_left
  have ne : s ≠ 0 := by
    intro hz
    obtain ⟨w,hw⟩ := P.exists_nonzero g
    obtain ⟨x,hx⟩ := P.exists_nonzero h
    obtain ⟨y,hy⟩ := P.exists_nonzero l
    obtain ⟨z,hz'⟩ := P.exists_nonzero r
    let i : P.Four g h l r := (((w,x),y),z)
    have nz : ¬ IsZero ((P.fourGenerators g h l r).obj i) :=
      P.not_isZero (P.not_isZero (P.not_isZero hw hx) hy) hz'
    let K := P.tag (((g*h)*l)*r)
    have iso : IsIso (K.map (P.wordLoop a i)) := by
      rw [P.tag_wordLoop]
      infer_instance
    have zf : P.wordLoop a i = 0 := by rw [hs, hz, zero_smul]
    apply nz
    rw [IsZero.iff_id_eq_zero]
    apply K.map_injective
    rw [K.map_id, K.map_zero]
    apply (cancel_mono (K.map (P.wordLoop a i))).mp
    rw [Category.id_comp, zero_comp, zf, K.map_zero]
  exact ⟨Units.mk0 s ne,hs⟩

/-- The two pentagon paths differ by a degree-dependent unit whenever
the triple comparison respects both actions and both balancings. -/
theorem exists_defect : ∃ ω, (P.homogeneousGrading a).HasDefect ω := by
  choose ω hω using ha.loop_scalar
  refine ⟨ω, ?_⟩
  rintro ⟨g,w⟩ ⟨h,x⟩ ⟨l,y⟩ ⟨r,z⟩
  let i : P.Four g h l r := (((w,x),y),z)
  let A := (P.comparisons a).reassociation
  let D := P.homogeneousGrading a
  let W := (P.tag g).obj w
  let X := (P.tag h).obj x
  let Y := (P.tag l).obj y
  let Z := (P.tag r).obj z
  have eq : (D.loop W X Y Z).hom = ω g h l r • 𝟙 _ := by
    let K := P.tag (((g*h)*l)*r)
    have e := congrArg K.map (hω g h l r i)
    change K.map (P.wordLoop a i) = K.map ((ω g h l r).val • 𝟙 _) at e
    rw [K.map_smul, K.map_id] at e
    exact (P.tag_wordLoop a i).symm.trans e
  change A.longPath W X Y Z = ω g h l r • A.shortPath W X Y Z
  rw [← D.loop_shortPath, eq, Linear.units_smul_comp, Category.id_comp]

/-- The scalar four-cochain calculated from the actual pentagons. -/
def defect : G → G → G → G → kˣ := ha.exists_defect.choose

/-- Every pentagon has scalar ratio `ha.defect g h l r`. -/
theorem hasDefect : (P.homogeneousGrading a).HasDefect ha.defect :=
  ha.exists_defect.choose_spec

end CompatibleReassociation
end CatLib.PicardMultiplication
