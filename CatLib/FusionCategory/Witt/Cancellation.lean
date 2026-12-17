/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:23:05 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Comparison
public import CatLib.FusionCategory.Witt.Regroup
public import CatLib.FusionCategory.Witt.CancelCenter
public import CatLib.FusionCategory.Deligne.CenterProduct

/-! # Detection of Witt equivalence by a single center

Following the criterion of Davydov, Müger, Nikshych and Ostrik, §5, we detect
`[X] = [Y]` by a Lagrangian algebra in `X ⊠ Yʳᵉᵛ`. The cancellation argument uses
the local category at the image of a Lagrangian in a complementary factor.

To pass from the group presentation to this criterion, test a category `X` by
whether `X ⊠ T` admits a Lagrangian for each `T`. These tests respect all relations
and are compatible with tensor product. Testing against `Yʳᵉᵛ` then suffices.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y Z : Model k}

/-- The exchange equivalence `X ⊠ Y ≃ Y ⊠ X`. -/
def tensorComm (X Y : Model k) : LinearBraidedEquivalence k (X.tensor Y).C (Y.tensor X).C :=
  (Y.tensorProduct X).swap.equivalence

/-- The associativity equivalence `((X ⊠ Y) ⊠ Z) ≃ (X ⊠ (Y ⊠ Z))`. -/
def tensorAssoc (X Y Z : Model k) :
    LinearBraidedEquivalence k ((X.tensor Y).tensor Z).C (X.tensor (Y.tensor Z)).C := by
  let h := (X.tensorProduct Y).regroup ((X.tensor Y).tensorProduct Z)
  let p := h.choose_spec.1.some
  let q := h.choose_spec.2.some
  exact (q.precompose (X' := X) (Y' := Y.tensor Z) .refl p.equivalence).equivalence.symm

/-- The Deligne product of two Drinfeld centers is again a Drinfeld center. -/
theorem IsCenter.tensor (h : IsCenter X) (g : IsCenter Y) : IsCenter (X.tensor Y) := by
  obtain ⟨B,c,b,⟨e⟩⟩ := h
  obtain ⟨D,d,f,⟨a⟩⟩ := g
  exact ⟨FusionProduct k B D, inferInstance, inferInstance,
    ⟨((centerTensorProduct k B D).precompose (X' := X) (Y' := Y) e a).equivalence⟩⟩

theorem HasLagrangian.tensor (h : HasLagrangian X) (g : HasLagrangian Y) :
    HasLagrangian (X.tensor Y) :=
  (((isCenter_iff_hasLagrangian X).mpr h).tensor
    ((isCenter_iff_hasLagrangian Y).mpr g)).hasLagrangian

/-- A center factor neither creates nor destroys the Lagrangian property. -/
theorem Product.hasLagrangian_iff (p : Product X Y Z) (h : HasLagrangian Y) :
    HasLagrangian Z ↔ HasLagrangian X :=
  ⟨p.cancel_center h,fun g => (g.tensor h).map p.equivalence⟩

theorem tensor_reverse_hasLagrangian (X : Model k) : HasLagrangian (X.tensor X.reverse) :=
  (center_hasLagrangian k X.C).map X.centerProduct.equivalence.symm

namespace Detection
/-- Two categories pass the same Lagrangian tests after adjoining any extra factor. -/
def tests (k : Type u) [Field k] [IsAlgClosed k] : Setoid (Model k) where
  r X Y := ∀ T : Model k, HasLagrangian (X.tensor T) ↔ HasLagrangian (Y.tensor T)
  iseqv := ⟨fun _ _ => Iff.rfl, fun h T => (h T).symm, fun h g T => (h T).trans (g T)⟩

/-- The quotient used to separate distinct Witt classes. -/
abbrev Classes (k : Type u) [Field k] [IsAlgClosed k] := Quotient (tests k)

/-- The class of a category under all the Lagrangian tests. -/
def mk (X : Model k) : Classes k := Quotient.mk _ X

theorem congr (e : LinearBraidedEquivalence k X.C Y.C) : mk X = mk Y := by
  apply Quotient.sound
  intro T
  exact hasLagrangian_congr (tensorCongr (X := X) (X' := Y) (Y := T) (Y' := T) e .refl)

theorem extend (h : (tests k).r X Y) (Z : Model k) :
    (tests k).r (X.tensor Z) (Y.tensor Z) := by
  intro T
  exact (hasLagrangian_congr (tensorAssoc X Z T)).trans
    ((h (Z.tensor T)).trans (hasLagrangian_congr (tensorAssoc Y Z T)).symm)

instance : Add (Classes k) where
  add := Quotient.map₂ Model.tensor (by
    intro X X' h Y Y' g
    apply (tests k).trans (extend h Y)
    apply (tests k).trans (Quotient.exact (congr (tensorComm X' Y)))
    exact (tests k).trans (extend g X') (Quotient.exact (congr (tensorComm Y' X'))))

instance : Zero (Classes k) := ⟨mk (center k (vec k).C)⟩

theorem mk_zero (h : HasLagrangian X) : mk X = 0 := by
  apply Quotient.sound
  intro T
  exact ((X.tensorProduct T).swap.hasLagrangian_iff h).trans
    (((center k (vec k).C).tensorProduct T).swap.hasLagrangian_iff
      (center_hasLagrangian k (vec k).C)).symm

theorem comm (a b : Classes k) : a + b = b + a := by
  induction a using Quotient.inductionOn with | _ X =>
  induction b using Quotient.inductionOn with | _ Y =>
  exact congr (tensorComm X Y)

theorem assoc (a b c : Classes k) : a + b + c = a + (b + c) := by
  induction a using Quotient.inductionOn with | _ X =>
  induction b using Quotient.inductionOn with | _ Y =>
  induction c using Quotient.inductionOn with | _ Z =>
  exact congr (tensorAssoc X Y Z)

theorem zero_left (a : Classes k) : 0 + a = a := by
  induction a using Quotient.inductionOn with | _ X =>
  apply Quotient.sound
  intro T
  let O := center k (vec k).C
  exact (hasLagrangian_congr (tensorAssoc O X T)).trans
    ((O.tensorProduct (X.tensor T)).swap.hasLagrangian_iff (center_hasLagrangian k _))

instance : Neg (Classes k) := ⟨fun a => mk a.out.reverse⟩

theorem cancel (a : Classes k) : -a + a = 0 := by
  rw [comm]
  change a + mk a.out.reverse = 0
  exact (congrArg (· + mk a.out.reverse) (Quotient.out_eq a).symm).trans
    (mk_zero (tensor_reverse_hasLagrangian a.out))

instance : AddCommGroup (Classes k) where
  __ := AddGroup.ofLeftAxioms assoc zero_left cancel
  add_comm := comm

theorem invariant : IsInvariant (@mk k _ _) where
  equiv _ _ e := congr e
  add _ _ _ p := congr p.equivalence
  zero B := mk_zero (center_hasLagrangian k B)

end Detection

/-- Equality of Witt classes is equivalent to the existence of a Lagrangian
algebra on the single prescribed product `X ⊠ Yʳᵉᵛ`. -/
theorem class_eq_iff_lagrangian_product (X Y : Model k) :
    classOf X = classOf Y ↔ HasLagrangian (X.tensor Y.reverse) := by
  refine ⟨fun h => ?_, class_eq_of_lagrangian_product X Y⟩
  have eq := congrArg (descend Detection.mk Detection.invariant) h
  rw [descend_classOf, descend_classOf] at eq
  have t : (Detection.tests k).r X Y := Quotient.exact eq
  exact (t Y.reverse).mpr (tensor_reverse_hasLagrangian Y)

/-- A categorical witness to `[X] = [Y]` consists of a fusion category `B` and
two complementary embeddings `X ⥤ Z(B) ← Yʳᵉᵛ`. -/
def CommonCenter (X Y : Model k) : Prop :=
  ∃ (B : Type (u+1)) (_ : Category.{u} B) (_ : FusionCategory k B),
    Nonempty (Product X Y.reverse (center k B))

/-- The single-center criterion, with the specified componentwise
braiding on `X ⊠ Yʳᵉᵛ`. -/
theorem class_eq_iff_isCenter (X Y : Model k) :
    classOf X = classOf Y ↔ IsCenter (X.tensor Y.reverse) :=
  (class_eq_iff_lagrangian_product X Y).trans (isCenter_iff_hasLagrangian _).symm

theorem class_eq_iff_commonCenter (X Y : Model k) :
    classOf X = classOf Y ↔ CommonCenter X Y := by
  rw [class_eq_iff_isCenter]
  constructor
  · rintro ⟨B,c,f,⟨e⟩⟩
    exact ⟨B,c,f,⟨(X.tensorProduct Y.reverse).postcompose (Z' := center k B) e⟩⟩
  · rintro ⟨B,c,f,⟨p⟩⟩
    exact ⟨B,c,f,⟨p.equivalence⟩⟩

/-- The kernel of `classOf` consists exactly of categories containing Lagrangian
algebras. The forward implication uses cancellation of a center. -/
theorem class_eq_zero_iff_hasLagrangian (X : Model k) :
    classOf X = 0 ↔ HasLagrangian X := by
  constructor
  · intro h
    let T := center k (vec k).C
    have e := congrArg (descend Detection.mk Detection.invariant) h
    rw [descend_classOf, map_zero] at e
    have t : (Detection.tests k).r X T := Quotient.exact e
    have g : HasLagrangian T := center_hasLagrangian k _
    exact (X.tensorProduct T).cancel_center g ((t T).mpr (g.tensor g))
  · exact fun h => ((isCenter_iff_hasLagrangian _).mpr h).class_eq_zero

/-- A nondegenerate braided fusion category has class zero precisely when
it is braided equivalent to the Drinfeld center of some fusion category. -/
theorem class_eq_zero_iff_isCenter (X : Model k) :
    classOf X = 0 ↔ IsCenter X :=
  (class_eq_zero_iff_hasLagrangian X).trans (isCenter_iff_hasLagrangian X).symm

/-- Completely anisotropic representatives of the same Witt class are
equivalent as linear braided tensor categories. -/
theorem anisotropic_unique (h : classOf X = classOf Y)
    (hx : IsCompletelyAnisotropic k X.C) (hy : IsCompletelyAnisotropic k Y.C) :
    Nonempty (LinearBraidedEquivalence k X.C Y.C) := by
  obtain ⟨B,c,f,⟨p⟩⟩ := (class_eq_iff_commonCenter X Y).mp h
  exact ⟨p.anisotropicEquivalence hx hy⟩

/-- Each Witt class has a completely anisotropic representative, unique up to
linear braided tensor equivalence. -/
theorem exists_unique_anisotropic (x : WittGroup k) :
    ∃ X : Model k, IsCompletelyAnisotropic k X.C ∧ classOf X = x ∧
      ∀ Y : Model k, IsCompletelyAnisotropic k Y.C → classOf Y = x →
        Nonempty (LinearBraidedEquivalence k X.C Y.C) := by
  obtain ⟨X,hx,e⟩ := exists_anisotropic x
  exact ⟨X,hx,e,fun _ hy f => anisotropic_unique (e.trans f.symm) hx hy⟩

/-- The stable formulation of Witt equivalence allows a different center on each
side of the braided equivalence `X ⊠ Z(A) ≃ Y ⊠ Z(B)`. -/
def StablyEquivalent (X Y : Model k) : Prop :=
  ∃ (A B : Type (u+1)) (_ : Category.{u} A) (_ : Category.{u} B)
    (_ : FusionCategory k A) (_ : FusionCategory k B),
    Nonempty (LinearBraidedEquivalence k (X.tensor (center k A)).C (Y.tensor (center k B)).C)

/-- A single-center decomposition supplies a stabilization with `A = Y`. -/
theorem CommonCenter.stable (h : CommonCenter X Y) : StablyEquivalent X Y := by
  obtain ⟨B,c,f,⟨p⟩⟩ := h
  let a := tensorCongr (X := X) (X' := X) (Y := center k Y.C)
    (Y' := Y.reverse.tensor Y) .refl Y.centerProduct.swap.equivalence.symm
  let b := (tensorAssoc X Y.reverse Y).symm
  let d := tensorComm (X.tensor Y.reverse) Y
  let e := tensorCongr (X := Y) (X' := Y) (Y := X.tensor Y.reverse)
    (Y' := center k B) .refl p.equivalence
  exact ⟨Y.C,B,inferInstance,c,inferInstance,f,⟨((a.trans b).trans d).trans e⟩⟩

/-- The stable definition of Witt equivalence agrees with equality in the group
presented by braided equivalences, Deligne products and centers. -/
theorem class_eq_iff_stablyEquivalent (X Y : Model k) :
    classOf X = classOf Y ↔ StablyEquivalent X Y := by
  refine ⟨fun h => ((class_eq_iff_commonCenter X Y).mp h).stable, ?_⟩
  rintro ⟨A,B,a,b,c,d,⟨e⟩⟩
  simpa only [tensor_class,center_zero,add_zero] using
    (of_equivalence (X := X.tensor (center k A)) (Y := Y.tensor (center k B)) e)

end CatLib.Witt
