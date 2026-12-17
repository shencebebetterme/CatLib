/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:59:46 +08:00
-/
module

public import CatLib.FusionCategory.Morita.TripleSchur
public import CatLib.FusionCategory.Grading.PicardHomogeneous

/-!
# Comparing balanced reassociations

For the same universal products, the comparison on any triple of
components is determined up to scalar. The scalars give a three-cochain
`s` with `β = s • α`. Thus the fourth class depends only on the
multiplication, independently of the chosen compatible reassociation.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CompatibleReassociation
open CategoryTheory TensorReassociation
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] {P : PicardMultiplication k G B} {a b : P.Reassociation}
    (ha : P.CompatibleReassociation a) (hb : P.CompatibleReassociation b)

include ha hb

/-- A single unit on every triple of degrees compares all the components
of the two isomorphisms, including nonsimple objects. -/
theorem exists_ratio : ∃ s : G → G → G → kˣ, ∀ g h l x y z,
    (b g h l).hom.app (x,y,z) = s g h l • (a g h l).hom.app (x,y,z) := by
  choose s hs using fun g h l =>
    (ha g h l).exists_smul (hb g h l) (P.hasInverse (g*(h*l)))
  exact ⟨s,hs⟩

/-- The two associators on the same homogeneous category differ by a
three-cochain depending only on the degrees. -/
theorem exists_rescale : ∃ s : G → G → G → kˣ, ∀ X Y Z,
    (P.comparisons b).reassociation.α X Y Z =
      ((P.homogeneousGrading a).rescale s).α X Y Z := by
  obtain ⟨s,hs⟩ := ha.exists_ratio hb
  refine ⟨s, ?_⟩
  rintro ⟨g,x⟩ ⟨h,y⟩ ⟨l,z⟩
  let e := (P.tagProductIso (mul_assoc g h l)).hom.app
    ((P.product g h).tensor.obj.toFunctor.obj (x,y),z)
  let F := P.tag (g*(h*l))
  change e ≫ F.map ((b g h l).hom.app (x,y,z)) =
    s g h l • (e ≫ F.map ((a g h l).hom.app (x,y,z)))
  rw [hs, F.map_units_smul, Linear.comp_units_smul]

/-- Any two scalar pentagon defects of compatible reassociations define
the same element of `H⁴(G,kˣ)`. -/
theorem class_eq {ω η : G → G → G → G → kˣ}
    (d : (P.homogeneousGrading a).HasDefect ω)
    (d' : (P.homogeneousGrading b).HasDefect η) :
    d'.obstruction₄ = d.obstruction₄ := by
  obtain ⟨s,hs⟩ := ha.exists_rescale hb
  have e : ((P.homogeneousGrading a).rescaled s).HasDefect η := by
    intro W X Y Z
    have t := d'.eq W X Y Z
    simp only [hs] at t
    exact t
  have w := e.unique (d.rescale s)
  subst η
  exact d.obstruction₄_rescale s

end CatLib.PicardMultiplication.CompatibleReassociation
