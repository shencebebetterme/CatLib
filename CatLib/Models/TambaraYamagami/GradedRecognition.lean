/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:09:04 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.ClassificationTheorem
public import CatLib.Models.TambaraYamagami.Parity
public import CatLib.TensorCategory.SimpleGroup.Properties
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.CategoryTheory.Monoidal.InversePairing
public import Mathlib.Algebra.Group.Shrink

/-!
# Recognition of Tambara–Yamagami categories from a grading

For a category graded by the group of order two, suppose the neutral
component is pointed and the odd component has a unique simple class.
Translation by each even line fixes that class. Frobenius reciprocity
then puts each even line in its square with multiplicity one. This gives
the labels and multiplication table needed by the classification theorem.

See Tambara and Yamagami, *Tensor categories with fusion rules of
self-duality for finite abelian groups* and quantum-topology R131.
-/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*}
    [CategoryTheory.Category C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C (Multiplicative (ZMod 2)))
local notation "odd" => Multiplicative.ofAdd (1 : ZMod 2)

/-- An enumeration of the neutral simples extends by the unique odd class. -/
def labelsOfGrading {A : Type*} (a : A ≃ {i // γ.degree i = 1})
    (m : SimpleClass C) (hm : γ.degree m = odd)
    (uniq : ∀ i, γ.degree i = odd → i = m) : Label A ≃ SimpleClass C := by
  let f : Label A → SimpleClass C
    | .grp x => (a x).val
    | .duality => m
  apply Equiv.ofBijective f
  constructor
  · rintro (x|_) (y|_) h
    · exact congrArg Label.grp (a.injective (Subtype.ext h))
    · exact absurd ((a x).property.symm.trans ((congrArg γ.degree h).trans hm))
        (show (1 : Multiplicative (ZMod 2)) ≠ odd by decide)
    · exact absurd ((a y).property.symm.trans ((congrArg γ.degree h.symm).trans hm))
        (show (1 : Multiplicative (ZMod 2)) ≠ odd by decide)
    · rfl
  · intro i
    have all (d : Multiplicative (ZMod 2)) : d = 1 ∨ d = odd := by revert d; decide
    rcases all (γ.degree i) with h | h
    · exact ⟨.grp (a.symm ⟨i,h⟩), congrArg Subtype.val (a.apply_symm_apply _)⟩
    · exact ⟨.duality, (uniq i h).symm⟩

/-- The unique odd simple is self-dual and fixed by tensoring with any
neutral simple. This determines the full fusion table before requiring
the group of labels to be commutative. -/
theorem fusion_of_grading {A : Type*} [AddGroup A] [DecidableEq A]
    (e : Label A ≃ SimpleClass C)
    (he : ∀ a, γ.degree (e (.grp a)) = 1) (hm : γ.degree (e .duality) = odd)
    (hi : ∀ a, IsTensorInvertible (e (.grp a)).rep)
    (mul : ∀ a b, Nonempty ((e (.grp a)).rep ⊗ (e (.grp b)).rep ≅ (e (.grp (a+b))).rep)) :
    ∀ a b c, fusionMultiplicity k (e a).rep (e b).rep (e c).rep = fusion a b c := by
  let m := e .duality
  have deg : γ.component k C odd m.rep := (γ.component_simple_rep _ _).mpr hm
  have same {X : C} [Simple X] (hx : γ.component k C odd X) : Nonempty (X ≅ m.rep) := by
    have h : γ.degree (SimpleClass.of X) = odd :=
      (γ.component_simple_rep _ _).mp
        ((γ.component k C odd).prop_of_iso (SimpleClass.repOfIso X).symm hx)
    obtain ⟨a,ha⟩ := e.surjective (SimpleClass.of X)
    cases a with
    | grp x =>
      exact absurd ((he x).symm.trans ((congrArg γ.degree ha).trans h))
        (show (1 : Multiplicative (ZMod 2)) ≠ odd by decide)
    | duality => exact ⟨(SimpleClass.repOfIso X).symm ≪≫ eqToIso (congrArg SimpleClass.rep ha.symm)⟩
  have sd : fusionDualClass k m = m := by
    let : Simple (m.repᘁ) := Simple.of_iso (fusionDualClassRepIso k m).symm
    obtain ⟨i⟩ := same (X := m.repᘁ) (by
      have s := γ.rightDual_support deg
      rwa [show (odd)⁻¹ = odd by decide] at s)
    simpa only [SimpleClass.of_rep] using
      (SimpleClass.of_eq_iff.mpr ⟨fusionDualClassRepIso k m ≪≫ i⟩)
  have coeff {a b d : Label A} (i : (e a).rep ⊗ (e b).rep ≅ (e d).rep) (c : Label A) :
      fusionMultiplicity k (e a).rep (e b).rep (e c).rep = if d = c then 1 else 0 := by
    refine (Linear.homCongr k (Iso.refl (e c).rep) i).finrank_eq.trans ?_
    simp only [simpleClass_hom_finrank, e.injective.eq_iff, eq_comm]
  have r (a : A) : Nonempty (m.rep ⊗ (e (.grp a)).rep ≅ m.rep) := by
    let := (hi a).simple_tensor_right m.rep
    exact same (by simpa using γ.tensor_support deg ((γ.component_simple_rep _ _).mpr (he a)))
  have l (a : A) : Nonempty ((e (.grp a)).rep ⊗ m.rep ≅ m.rep) := by
    let := (hi a).simple_tensor m.rep
    exact same (by simpa using γ.tensor_support ((γ.component_simple_rep _ _).mpr (he a)) deg)
  rintro (x|_) (y|_) z
  · rw [coeff (mul x y).some]
    cases z <;> simp [fusion]
  · rw [coeff (l x).some]
    cases z <;> simp [fusion]
  · rw [coeff (r y).some]
    cases z <;> simp [fusion]
  · cases z with
    | grp x =>
      have tr := simpleFusionMatrix_dual k m
      rw [sd] at tr
      have a := congrArg (fun M => M (e (.grp x)) m) tr
      change (fusionMultiplicity k m.rep m.rep (e (.grp x)).rep : ℤ) =
        (fusionMultiplicity k m.rep (e (.grp x)).rep m.rep : ℤ) at a
      exact (Int.ofNat_inj.mp a).trans (by simpa using coeff (r x).some .duality)
    | duality =>
      apply Nat.eq_zero_of_not_pos
      intro p
      have bad := γ.tensor_support deg deg m (Module.finrank_pos_iff_exists_ne_zero.mp p)
      exact absurd (hm.symm.trans bad) (show odd ≠ odd * odd by decide)

/-- Recover the group, the neutral lines and the full table directly from
the grading. No assumption about the size of the Hom spaces relative to
the ground field is needed for this step. -/
theorem exists_labels_of_grading (pt : IsPointedTensorCategory (C := γ.Component 1))
    (one : ∃! i, γ.degree i = odd) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (x : G → γ.Component 1) (e : Label (Additive G) ≃ SimpleClass C),
      TensorCategory.IsGroupOfSimples x ∧
      (∀ a, Nonempty ((e (.grp (Additive.ofMul a))).rep ≅ (x a).obj)) ∧
      γ.degree (e .duality) = odd ∧
      ∀ a b c, fusionMultiplicity k (e a).rep (e b).rep (e c).rep = fusion a b c := by
  obtain ⟨m, hm, uniq⟩ := one
  let := γ.neutralFusionCategory
  let : Simple (𝟙_ (γ.Component 1)) := FusionCategory.simpleUnit k
  let := SimpleClass.fintype k (γ.Component 1)
  let s := simpleClassEquivTensorUnits pt
  let U := (Skeleton (γ.Component 1))ˣ
  let : Finite U := Finite.of_equiv _ s
  let G := Shrink.{0} U
  let u : G ≃* U := { (equivShrink _).symm with map_mul' := equivShrink_symm_mul }
  let : Finite G := Finite.of_equiv _ u.symm.toEquiv
  let := Fintype.ofFinite G
  let x (a : G) := (s.symm (u a)).rep
  have hx : TensorCategory.IsGroupOfSimples x := pt.isGroupOfSimples.comp_mulEquiv u
  let even := (u.toEquiv.trans s.symm).trans (γ.componentSimpleEquiv 1)
  let e := labelsOfGrading γ (Additive.toMul.trans even) m hm uniq
  let i (a : G) : (e (.grp (Additive.ofMul a))).rep ≅ (x a).obj := by
    let := hx.simple a
    let := γ.simple_underlying (x a)
    exact SimpleClass.repOfIso (x a).obj
  refine ⟨G, inferInstance, inferInstance, inferInstance, x, e, hx, fun a => ⟨i a⟩,
    hm, fusion_of_grading γ e (fun a => (even a.toMul).property) hm ?_ ?_⟩
  · intro a
    let := hx.simple a.toMul
    exact ((pt (x a.toMul) inferInstance).map (γ.component k C 1).ι).of_iso (i a.toMul).symm
  · intro a b
    obtain ⟨j⟩ := hx.tensor_iso a.toMul b.toMul
    exact ⟨(i a.toMul ⊗ᵢ i b.toMul) ≪≫ (γ.component k C 1).ι.mapIso j ≪≫ (i (a+b).toMul).symm⟩

end CatLib.TambaraYamagami

namespace CatLib.FusionGrading
open scoped Classical
open CategoryTheory

/-- An object representing every simple in a component determines a
unique ambient simple class of that degree. -/
theorem existsUnique_degree_of_simple {k C G : Type*} [Field k] [IsAlgClosed k]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] [Group G]
    (γ : FusionGrading k C G) {g : G} {X : C} [Simple X]
    (hx : γ.component k C g X)
    (uniq : ∀ Y, γ.component k C g Y → Simple Y → Nonempty (Y ≅ X)) :
    ∃! i, γ.degree i = g := by
  refine ⟨SimpleClass.of X, (γ.component_simple_rep _ _).mp
    ((γ.component k C g).prop_of_iso (SimpleClass.repOfIso X).symm hx), fun i hi => ?_⟩
  simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr
    (uniq i.rep ((γ.component_simple_rep _ _).mpr hi) inferInstance)

end CatLib.FusionGrading

namespace CatLib.TambaraYamagami
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- Recognition in the universe of the matrix model. The abelian group
identifies the simple classes of the neutral component and the given
category is tensor equivalent to the associated Tambara–Yamagami model. -/
theorem classification_of_grading {k : Type} [Field k] [IsAlgClosed k]
    {C : Type*} [CategoryTheory.Category.{0} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C (Multiplicative (ZMod 2)))
    (pt : IsPointedTensorCategory (C := γ.Component 1))
    {X : C} [Simple X] (hx : γ.component k C (Multiplicative.ofAdd 1) X)
    (uniq : ∀ Y, γ.component k C (Multiplicative.ofAdd 1) Y → Simple Y → Nonempty (Y ≅ X)) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (_ : DecidableEq A)
      (χ : A → A → kˣ) (τ : k) (_ : IsParameterPair χ τ)
      (E : C ≌ Category χ τ), Nonempty E.functor.Monoidal ∧ E.functor.Linear k ∧
      ∃ x : Multiplicative A → γ.Component 1, TensorCategory.IsGroupOfSimples x := by
  obtain ⟨G,group,fin,dec,x,e,hx',_,_,h⟩ :=
    exists_labels_of_grading γ pt (γ.existsUnique_degree_of_simple hx uniq)
  let := commutativeGroupOfFusion k e (split_of_isAlgClosed C k) h
  obtain ⟨χ,τ,params,E,mono,lin⟩ := classification k e h
  exact ⟨Additive G, inferInstance, inferInstance, inferInstance,
    χ, τ, params, E, mono, lin, x, hx'⟩

end CatLib.TambaraYamagami
