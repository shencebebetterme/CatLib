/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:14:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardReassociationScale
public import CatLib.FusionCategory.Grading.PicardPentagon

/-! # The torsor of balanced reassociations

Fix the actual bimodule product functors. The points are all compatible
systems of triple isomorphisms satisfying the pentagon, modulo scalar
tensorators of the identity. An element of `H³(G,kˣ)` acts by multiplying
each triple isomorphism by the corresponding cocycle value. The torsor
is independent of the system chosen to witness nonemptiness.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§8 on associativity constraints extending a fixed system of products.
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

/-- A two-cochain `q` intertwines two actual reassociations when
`q(X,Y) = q(g,h) • 𝟙` obeys the associativity diagram of a tensorator.
The two families have the same underlying tensor bifunctor. -/
def TensoratorCommutes (a b : P.Reassociation) (q : G → G → kˣ) : Prop :=
  let A := (P.comparisons a).reassociation
  let D := P.homogeneousGrading a
  ∀ X Y Z, A.right (D.tensorator q X Y) Z ≫ D.tensorator q (A.tensor X Y) Z ≫ A.α X Y Z =
    (P.comparisons b).reassociation.α X Y Z ≫ A.left X (D.tensorator q Y Z) ≫
      D.tensorator q X (A.tensor Y Z)

/-- Passing to scalar coordinates preserves the concrete tensorator square. -/
theorem tensorator_scale_iff (a : P.Reassociation) (j l : G → G → G → kˣ) (q : G → G → kˣ) :
    P.TensoratorCommutes (P.scale a j) (P.scale a l) q ↔
      (P.homogeneousGrading a).Intertwines j l q := by
  simp only [TensoratorCommutes, P.scale_α]
  rfl

namespace CoherentReassociation

/-- Identify balanced associators by scalar tensorators of the identity. -/
def isomorphism : Setoid P.CoherentReassociation where
  r a b := ∃ q, P.TensoratorCommutes a.val b.val q
  iseqv := {
    refl a := by
      refine ⟨1, ?_⟩
      simpa only [P.scale_one] using
        (P.tensorator_scale_iff a.val 1 1 1).mpr (Intertwines.refl _ _)
    symm := by
      rintro a b ⟨q,h⟩
      obtain ⟨j,ej,_⟩ := a.property.1.existsUnique_scale b.property.1
      have e := P.tensorator_scale_iff a.val 1 j q
      have t := P.tensorator_scale_iff a.val j 1 q⁻¹
      rw [ej, P.scale_one] at e t
      exact ⟨q⁻¹,t.mpr (e.mp h).symm⟩
    trans := by
      rintro a b c ⟨q,h⟩ ⟨p,t⟩
      obtain ⟨j,ej,_⟩ := a.property.1.existsUnique_scale b.property.1
      obtain ⟨l,el,_⟩ := a.property.1.existsUnique_scale c.property.1
      have h₁ := P.tensorator_scale_iff a.val 1 j q
      have h₂ := P.tensorator_scale_iff a.val j l p
      have h₃ := P.tensorator_scale_iff a.val 1 l (q*p)
      rw [ej, P.scale_one] at h₁
      rw [ej, el] at h₂
      rw [el, P.scale_one] at h₃
      exact ⟨q*p,h₃.mpr ((h₁.mp h).trans (h₂.mp t))⟩ }

/-- Isomorphism classes of actual coherent reassociations of `P`. -/
abbrev Classes := Quotient (isomorphism P)

variable {P}

/-- The class of an actual choice of balanced associator. -/
def classOf (a : P.CoherentReassociation) : Classes P := Quotient.mk _ a

theorem classOf_eq_iff (a b : P.CoherentReassociation) :
    classOf a = classOf b ↔ ∃ q, P.TensoratorCommutes a.val b.val q := Quotient.eq

end CoherentReassociation

namespace CompatibleReassociation
variable {P} {a : P.Reassociation} (ha : P.CompatibleReassociation a)

/-- The fourth class vanishes exactly when some compatible system of
triple maps on these products satisfies every pentagon. -/
theorem nonempty_coherent_iff :
    Nonempty P.CoherentReassociation ↔ ha.hasDefect.obstruction₄ = 0 :=
  ha.correctionEquiv.nonempty_congr.symm.trans ha.hasDefect.nonempty_correction_iff

/-- Scalar correction classes and actual balanced associator classes
agree, with their tensorator relations defined independently. -/
def correctionClassesEquiv :
    Correction.Classes (P.homogeneousGrading a) ≃ CoherentReassociation.Classes P :=
  Quotient.congr ha.correctionEquiv (fun j l =>
    exists_congr fun q => (P.tensorator_scale_iff a j.val l.val q).symm)

theorem correctionClassesEquiv_mk (j : (P.homogeneousGrading a).Correction) :
    ha.correctionClassesEquiv (Quotient.mk (Correction.isomorphism _) j) =
      CoherentReassociation.classOf (ha.correctionEquiv j) := rfl

end CompatibleReassociation

namespace CoherentReassociation
variable {P} (b : P.CoherentReassociation)
local notation "H³" => groupCohomology (trivialAssociatorCoefficients G kˣ) 3

/-- At an actual coherent system `b`, the constant cochain `1` solves
the correction equation. -/
def identityCorrection : (P.homogeneousGrading b.val).Correction :=
  ⟨1, (P.scale_pentagon_iff b.val 1).mp (by rw [P.scale_one]; exact b.property.2)⟩

/-- A cocycle acts by rescaling the actual comparison isomorphisms. -/
def twist {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) : P.CoherentReassociation :=
  b.property.1.correctionEquiv (b.identityCorrection.twist hz)

@[simp] theorem twist_val {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) :
    (b.twist hz).val = P.scale b.val z := by
  change P.scale b.val (1 * z) = _
  rw [one_mul]

theorem twist_app {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) (g h l : G) (i) :
    ((b.twist hz).val g h l).hom.app i = z g h l • (b.val g h l).hom.app i := by
  rw [twist_val, scale_app]

/-- Coordinates based at one actual system of associativity isomorphisms. -/
def classification : Classes P ≃ H³ :=
  b.property.1.correctionClassesEquiv.symm.trans b.identityCorrection.classification

theorem classification_mk (j : (P.homogeneousGrading b.val).Correction) :
    b.classification (classOf (b.property.1.correctionEquiv j)) = b.identityCorrection.coordinate j := by
  rw [← b.property.1.correctionClassesEquiv_mk, classification, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

@[simp] theorem classification_self : b.classification (classOf b) = 0 := by
  have e : b.property.1.correctionEquiv b.identityCorrection = b :=
    Subtype.ext (P.scale_one b.val)
  simpa only [e, Correction.coordinate_self] using b.classification_mk b.identityCorrection

/-- Twisting a system by `z` adds `[z]` in the coordinates at any base system. -/
theorem classification_twist (c : P.CoherentReassociation) {z : G → G → G → kˣ}
    (hz : IsAssociatorCocycle z) :
    b.classification (classOf (c.twist hz)) =
      b.classification (classOf c) + hz.cohomologyClass := by
  obtain ⟨j,rfl⟩ := b.property.1.correctionEquiv.surjective c
  have e : (b.property.1.correctionEquiv j).twist hz =
      b.property.1.correctionEquiv (j.twist hz) := by
    apply Subtype.ext
    rw [twist_val, CompatibleReassociation.correctionEquiv_val,
      CompatibleReassociation.correctionEquiv_val]
    exact (P.scale_mul b.val j.val z).symm
  rw [e, classification_mk, classification_mk, ← j.coordinate_twist hz, Correction.coordinate_add]

/-- Changing the base system translates the coordinates by the intervening class. -/
theorem classification_add (c : P.CoherentReassociation) (x : Classes P) :
    b.classification (classOf c) + c.classification x = b.classification x := by
  obtain ⟨z,hz,e⟩ := exists_associatorCocycle_of_class (c.classification x)
  have t : classOf (c.twist hz) = x := by
    apply c.classification.injective
    rw [classification_twist, classification_self, zero_add, e]
  rw [← e, ← b.classification_twist c hz, t]

/-- A coordinate equivalence based at an isomorphism class. -/
def chart (x : Classes P) : Classes P ≃ H³ :=
  Quotient.liftOn x classification (by
    intro a c h
    have e : classOf a = classOf c := Quotient.sound h
    apply Equiv.ext
    intro y
    have t := a.classification_add c y
    rw [← e, classification_self, zero_add] at t
    exact t.symm)

theorem chart_add (x y z : Classes P) : chart x y + chart y z = chart x z := by
  refine Quotient.inductionOn x fun a => ?_
  exact Quotient.inductionOn y fun c => a.classification_add c z

@[simp] theorem chart_self (x : Classes P) : chart x x = 0 :=
  Quotient.inductionOn x classification_self

/-- Once a coherent choice exists, the actual systems up to scalar
tensorator form an `H³(G,kˣ)` torsor. Only nonemptiness uses `b`. -/
@[instance_reducible] def torsor : AddTorsor H³ (Classes P) where
  nonempty := ⟨classOf b⟩
  vadd ξ x := (chart x).symm ξ
  vsub x y := chart y x
  zero_vadd x := (chart x).symm_apply_eq.mpr (chart_self x).symm
  add_vadd ξ η x := by
    change (chart x).symm (ξ + η) = (chart ((chart x).symm η)).symm ξ
    apply (chart x).injective
    rw [Equiv.apply_symm_apply, ← chart_add x ((chart x).symm η),
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, add_comm]
  vsub_vadd' x y := (chart y).symm_apply_apply x
  vadd_vsub' ξ x := (chart x).apply_symm_apply ξ

theorem torsor_eq (c : P.CoherentReassociation) : b.torsor = c.torsor := rfl

/-- Subtracting two actual systems computes the class of their unique
ratio cocycle. The witness `b` of nonemptiness does not affect this class. -/
theorem vsub_twist (c : P.CoherentReassociation) {z : G → G → G → kˣ}
    (hz : IsAssociatorCocycle z) :
    letI := b.torsor
    classOf (c.twist hz) -ᵥ classOf c = hz.cohomologyClass := by
  change c.classification (classOf (c.twist hz)) = _
  rw [classification_twist, classification_self, zero_add]

/-- The intrinsic torsor action sends `[c]` to the class of the actual
family with components `z(g,h,l) • c(g,h,l)`. -/
theorem vadd_mk (c : P.CoherentReassociation) {z : G → G → G → kˣ}
    (hz : IsAssociatorCocycle z) :
    letI := b.torsor
    hz.cohomologyClass +ᵥ classOf c = classOf (c.twist hz) := by
  apply c.classification.symm_apply_eq.mpr
  rw [classification_twist, classification_self, zero_add]

end CoherentReassociation

/-- If `O₄ = 0`, the actual coherent systems on the fixed products, up to
scalar tensorators, form an `H³(G,kˣ)` torsor. -/
@[instance_reducible] def CompatibleReassociation.coherentTorsor {P : PicardMultiplication k G B}
    {a : P.Reassociation} (ha : P.CompatibleReassociation a)
    (h : ha.hasDefect.obstruction₄ = 0) :
    AddTorsor (groupCohomology (trivialAssociatorCoefficients G kˣ) 3)
      (CoherentReassociation.Classes P) :=
  (Classical.choice (ha.nonempty_coherent_iff.mpr h)).torsor

end CatLib.PicardMultiplication
