/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:12:35 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardRatio
public import CatLib.FusionCategory.Grading.RegularNeutral
public import CatLib.TensorCategory.Extension.CorrectionTorsor

/-! # Cochains and actual balanced associativity comparisons

The four squares defining a balanced triple comparison are homogeneous in
its components. Hence `j : G → G → G → kˣ` acts directly on the chosen
natural isomorphisms, preserving all four squares. The action is simply
transitive before imposing the pentagon. After imposing it, every actual
balanced associator is obtained from a unique successful correction.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§8, on systems of products and choices of associativity constraints.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory TensorReassociation GradedStructure
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B)

/-- An actual family of isomorphisms of triple products, compatible with
both actions and both balancings, satisfying the pentagon on every tuple. -/
abbrev CoherentReassociation :=
  {a : P.Reassociation // P.CompatibleReassociation a ∧
    ∀ Z, (P.comparisons a).reassociation.PentagonAt Z}

/-- Rescale the threefold product isomorphism on `M_g × M_h × M_l`
by `j g h l`, and its inverse by the reciprocal. -/
def scale (a : P.Reassociation) (j : G → G → G → kˣ) : P.Reassociation :=
  fun g h l => scaleNatIso (j g h l) (a g h l)

theorem scale_app (a : P.Reassociation) (j : G → G → G → kˣ) (g h l : G) (i) :
    (P.scale a j g h l).hom.app i = j g h l • (a g h l).hom.app i := rfl

@[simp] theorem scale_one (a : P.Reassociation) : P.scale a 1 = a := by
  funext g h l
  apply Iso.ext
  ext i
  rw [scale_app]
  exact one_smul _ _

theorem scale_mul (a : P.Reassociation) (j l : G → G → G → kˣ) :
    P.scale a (j*l) = P.scale (P.scale a j) l := by
  funext x y z
  apply Iso.ext
  ext i
  simp only [scale_app, Pi.mul_apply, smul_smul, mul_comm]

/-- On the orthogonal sum the new associator is exactly `j(g,h,l) • α`. -/
theorem scale_α (a : P.Reassociation) (j : G → G → G → kˣ) (X Y Z : P.Homogeneous) :
    (P.comparisons (P.scale a j)).reassociation.α X Y Z =
      ((P.homogeneousGrading a).rescale j).α X Y Z := by
  obtain ⟨g,x⟩ := X
  obtain ⟨h,y⟩ := Y
  obtain ⟨l,z⟩ := Z
  let e := (P.tagProductIso (mul_assoc g h l)).hom.app
    ((P.product g h).tensor.obj.toFunctor.obj (x,y),z)
  let F := P.tag (g*(h*l))
  change e ≫ F.map (j g h l • (a g h l).hom.app (x,y,z)) =
    j g h l • (e ≫ F.map ((a g h l).hom.app (x,y,z)))
  rw [F.map_units_smul, Linear.comp_units_smul]

/-- The pentagon on rescaled comparison maps is precisely the pentagon
equation used to define successful cochain corrections. -/
theorem scale_pentagon_iff (a : P.Reassociation) (j : G → G → G → kˣ) :
    (∀ Z, (P.comparisons (P.scale a j)).reassociation.PentagonAt Z) ↔
      ∀ Z, ((P.homogeneousGrading a).rescale j).PentagonAt Z := by
  constructor
  · intro h Z W X Y
    have e := h Z W X Y
    simp only [P.scale_α] at e
    exact e
  · intro h Z W X Y
    simp only [P.scale_α]
    exact h Z W X Y

/-- Distinct cochains are detected by nonzero homogeneous triples. -/
theorem scale_injective (a : P.Reassociation) : Function.Injective (P.scale a) := by
  intro j l eq
  funext x y z
  let D := P.homogeneousGrading a
  let A := (P.comparisons a).reassociation
  obtain ⟨X,hx,nx⟩ := D.nonempty x
  obtain ⟨Y,hy,ny⟩ := D.nonempty y
  obtain ⟨Z,hz,nz⟩ := D.nonempty z
  have t : (D.rescale j).α X Y Z = (D.rescale l).α X Y Z := by
    rw [← P.scale_α, ← P.scale_α, eq]
  rw [D.rescale_α, D.rescale_α, hx, hy, hz] at t
  have ne : A.α X Y Z ≠ 0 := by
    intro zf
    let := D.iso
    apply D.tensor_nonzero (D.tensor_nonzero nx ny) nz
    exact (cancel_mono (A.α X Y Z)).mp (by simpa using zf)
  exact Units.ext (smul_left_injective k ne t)

namespace CompatibleReassociation
variable {P} {a b : P.Reassociation} (ha : P.CompatibleReassociation a)
include ha

/-- Multiplication by a unit scalar on each triple preserves both outer
lineator squares and the two internal balancing squares. -/
theorem scale (j : G → G → G → kˣ) : P.CompatibleReassociation (P.scale a j) := by
  intro g h l
  let X := P.piece (g*(h*l))
  let r := j g h l
  have lmap (T : B) {m n : X.carrier} (f : m ⟶ n) : T ⊴ₗ (r • f) = r • (T ⊴ₗ f) := by
    let F := MonoidalLeftAction.actionLeft X.carrier T
    let : F.Linear k := (X.leftBy T).2
    exact F.map_units_smul r f
  have rmap (T : B) {m n : X.carrier} (f : m ⟶ n) : (r • f) ⊵ᵣ T = r • (f ⊵ᵣ T) := by
    let F := MonoidalRightAction.actionRight X.carrier T
    let : F.Linear k := (X.rightBy T).2
    exact F.map_units_smul r f
  constructor
  · intro T m n p
    erw [P.scale_app, P.scale_app, lmap, Linear.comp_units_smul, Linear.comp_units_smul,
      Linear.units_smul_comp, (ha g h l).left]
  · intro T m n p
    erw [P.scale_app, P.scale_app, rmap, Linear.comp_units_smul, Linear.units_smul_comp,
      (ha g h l).right]
  · intro T m n p
    erw [P.scale_app, P.scale_app, Linear.comp_units_smul, Linear.units_smul_comp, (ha g h l).balance₁]
  · intro T m n p
    erw [P.scale_app, P.scale_app, Linear.comp_units_smul, Linear.comp_units_smul,
      Linear.units_smul_comp, (ha g h l).balance₂]

/-- With the product functors fixed, any other balanced reassociation
equals `j • a` for one and only one three-cochain. -/
theorem existsUnique_scale (hb : P.CompatibleReassociation b) :
    ∃! j, P.scale a j = b := by
  obtain ⟨j,hj⟩ := ha.exists_ratio hb
  have e : P.scale a j = b := by
    funext g h l
    apply Iso.ext
    apply NatTrans.ext
    exact funext fun i => (hj g h l i.1 i.2.1 i.2.2).symm
  exact ⟨j,e,fun _ eq => P.scale_injective a (eq.trans e.symm)⟩

/-- Corrections are in bijection with *all* compatible systems satisfying
the pentagon, prior to quotienting by tensorators. -/
def correctionEquiv : (P.homogeneousGrading a).Correction ≃ P.CoherentReassociation :=
  Equiv.ofBijective (fun j => ⟨P.scale a j.val, ha.scale j.val,
    (P.scale_pentagon_iff a j.val).mpr j.property⟩) (by
      constructor
      · intro j l eq
        exact Subtype.ext (P.scale_injective a (congrArg Subtype.val eq))
      · intro b
        obtain ⟨j,e,_⟩ := ha.existsUnique_scale b.property.1
        refine ⟨⟨j, (P.scale_pentagon_iff a j).mp ?_⟩, Subtype.ext e⟩
        rw [e]
        exact b.property.2)

@[simp] theorem correctionEquiv_val (j : (P.homogeneousGrading a).Correction) :
    (ha.correctionEquiv j).val = P.scale a j.val := rfl

end CompatibleReassociation
end CatLib.PicardMultiplication
