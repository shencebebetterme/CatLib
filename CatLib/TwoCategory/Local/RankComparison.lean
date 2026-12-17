/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:25:22 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Rank
public import CatLib.TwoCategory.TwoVect.Evaluation
public import CatLib.CategoryTheory.Semisimple.FunctorEquivalence

/-! # Comparing ranks in arbitrary universes

Extend a matching of simple classes to a linear functor using evaluation
on simples. For a product of categories the simple objects are supported
at one coordinate, so the simple classes form a disjoint union.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory Limits MonoidalCategory
universe u v w t

/-- A bijection of simple classes gives an equivalence of split 2-vector spaces
without imposing any relation between the universes of spaces and scalars. -/
theorem equivalent_of_simpleEquiv {k : Type w} [Field k] (A B : TwoVect.{v,u} k)
    (sa : IsSplit k A) (sb : IsSplit k B) (e : SimpleClass A ≃ SimpleClass B) :
    Nonempty (Bicategory.Equivalence A B) := by
  obtain ⟨F, hF⟩ := exists_on_simples sa (Y := B) (fun i => (e i).rep)
  let := SimpleClass.isEquivalence_of_simpleEquiv F.obj e
    (fun i => Classical.choice (hF i)) sb A.semisimple B.semisimple
  let : F.obj.asEquivalence.functor.Additive := inferInstanceAs F.obj.Additive
  let : F.obj.asEquivalence.functor.Linear k := inferInstanceAs (F.obj.Linear k)
  exact ⟨ofEquivalence F.obj.asEquivalence⟩

/-- Equal ranks classify finite semisimple linear categories over an
algebraically closed field in any object and hom universes. -/
theorem equivalent_of_rank_eq {k : Type w} [Field k] [IsAlgClosed k] (A B : TwoVect.{v,u} k)
    (h : rank A = rank B) : Nonempty (Bicategory.Equivalence A B) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := A)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := B)
  let := Fintype.ofFinite (SimpleClass A)
  let := Fintype.ofFinite (SimpleClass B)
  refine equivalent_of_simpleEquiv A B (split_of_isAlgClosed A k) (split_of_isAlgClosed B k)
    (Fintype.equivOfCardEq ?_)
  simpa only [rank, Nat.card_eq_fintype_card] using h

section Products
open scoped Classical ZeroObject
variable {I : Type t} {D : I → Type u} [∀ i, Category.{v} (D i)]
  [∀ i, HasZeroObject (D i)] [∀ i, HasZeroMorphisms (D i)]
  [HasZeroMorphisms (∀ i, D i)]

omit [∀ i, HasZeroObject (D i)] in
private theorem zero_apply {X Y : ∀ i, D i} (i : I) : (0 : X ⟶ Y) i = 0 := by
  let z : Y ⟶ Y := fun _ => 0
  have h := congrFun (HasZeroMorphisms.zero_comp X z) i
  exact h.symm.trans (show (0 : X ⟶ Y) i ≫ (0 : Y i ⟶ Y i) = 0 from comp_zero)

private def point (i : I) (S : D i) : ∀ j, D j := Function.update (fun j => (0 : D j)) i S

private def pointIso (i : I) (S : D i) : point i S i ≅ S :=
  eqToIso (Function.update_self i S (fun j => (0 : D j)))

omit [∀ i, HasZeroMorphisms (D i)] [HasZeroMorphisms (∀ i, D i)] in
private theorem pointZero (i : I) (S : D i) {j : I} (h : j ≠ i) :
    IsZero (point i S j) := by
  rw [point, Function.update_of_ne h]
  exact isZero_zero _

private def extend {X Y : ∀ i, D i} (i : I) (f : X i ⟶ Y i) : X ⟶ Y :=
  Pi.single (M := fun j => X j ⟶ Y j) i f

omit [∀ i, HasZeroObject (D i)] [HasZeroMorphisms (∀ i, D i)] in
private theorem extend_self {X Y : ∀ i, D i} (i : I) (f : X i ⟶ Y i) :
    extend (X := X) (Y := Y) i f i = f :=
  Pi.single_eq_same (M := fun j => X j ⟶ Y j) i f

omit [HasZeroMorphisms (∀ i, D i)] in
private theorem mono_apply {X Y : ∀ i, D i} (f : X ⟶ Y) [Mono f] (i : I) :
    Mono (f i) := by
  constructor
  intro Z g h e
  let a : point i Z ⟶ X := extend i ((pointIso i Z).hom ≫ g)
  let b : point i Z ⟶ X := extend i ((pointIso i Z).hom ≫ h)
  have ha : a i = (pointIso i Z).hom ≫ g := extend_self (X := point i Z) (Y := X) i _
  have hb : b i = (pointIso i Z).hom ≫ h := extend_self (X := point i Z) (Y := X) i _
  have he : a = b := by
    apply (cancel_mono f).mp
    funext j
    by_cases hji : j = i
    · subst j
      change a i ≫ f i = b i ≫ f i
      rw [ha, hb, Category.assoc, Category.assoc, e]
    · exact (pointZero i Z hji).eq_of_src _ _
  exact (cancel_epi (pointIso i Z).hom).mp (ha.symm.trans ((congrFun he i).trans hb))

private theorem pointSimple (i : I) (S : D i) [Simple S] : Simple (point i S) := by
  have : Simple (point i S i) := Simple.of_iso (pointIso i S)
  constructor
  intro X f mf
  have m (j : I) : Mono (f j) := mono_apply f j
  rw [isIso_pi_iff]
  constructor
  · intro h e
    exact (Simple.mono_isIso_iff_nonzero (f i)).mp (h i)
      ((congrFun e i).trans (zero_apply i))
  · intro h j
    by_cases hji : j = i
    · subst j
      apply isIso_of_mono_of_nonzero
      intro z
      apply h
      funext j
      rw [zero_apply]
      by_cases hj : j = i
      · subst j; exact z
      · exact (pointZero i S hj).eq_zero_of_tgt _
    · have hz := pointZero i S hji
      have e : f j = ((IsZero.of_mono (f j) hz).iso hz).hom := hz.eq_of_tgt _ _
      rw [e]
      infer_instance

private theorem mono_lift {X : ∀ i, D i} [Simple X] {i : I} {S : D i}
    (f : S ⟶ X i) [Mono f] (nf : f ≠ 0) :
    Nonempty (point i S ≅ X) ∧ IsIso f := by
  let a : point i S ⟶ X := extend i ((pointIso i S).hom ≫ f)
  have ha : a i = (pointIso i S).hom ≫ f := extend_self (X := point i S) (Y := X) i _
  have : Mono a := by
    constructor
    intro Z g h e
    funext j
    by_cases hji : j = i
    · subst j
      have ma : Mono (a i) := by rw [ha]; infer_instance
      exact (cancel_mono (a i)).mp (congrFun e i)
    · exact (pointZero i S hji).eq_of_tgt _ _
  have iso : IsIso a := by
    apply isIso_of_mono_of_nonzero
    intro zero
    apply nf
    apply (cancel_epi (pointIso i S).hom).mp
    rw [← ha, comp_zero]
    exact (congrFun zero i).trans (zero_apply i)
  refine ⟨⟨asIso a⟩, ?_⟩
  have iso' := (isIso_pi_iff a).mp iso i
  rw [ha] at iso'
  exact IsIso.of_isIso_comp_left (pointIso i S).hom f

/-- The simple classes of a product are the disjoint union of the simple
classes of its factors. The indexing type may be infinite. -/
@[no_expose] def simpleClassPiEquiv (D : I → Type u) [∀ i, Category.{v} (D i)]
    [∀ i, HasZeroObject (D i)] [∀ i, HasZeroMorphisms (D i)]
    [HasZeroMorphisms (∀ i, D i)] :
    (Σ i, SimpleClass (D i)) ≃ SimpleClass (∀ i, D i) := by
  let simple (i : I) (s : SimpleClass (D i)) := pointSimple i s.rep
  apply Equiv.ofBijective (fun p => SimpleClass.of (point p.1 p.2.rep))
  constructor
  · rintro ⟨i,s⟩ ⟨j,t⟩ h
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp h
    have hij : i = j := by
      by_contra n
      exact Simple.not_isZero s.rep ((pointZero j t.rep n).of_iso
        ((pointIso i s.rep).symm ≪≫ Pi.isoApp e i))
    subst j
    have he := SimpleClass.of_eq_iff.mpr
      ⟨(pointIso i s.rep).symm ≪≫ Pi.isoApp e i ≪≫ pointIso i t.rep⟩
    have : s = t := by simpa using he
    subst t
    rfl
  · intro t
    let X := t.rep
    have nz : ∃ i, 𝟙 (X i) ≠ 0 := by
      by_contra! h
      apply id_nonzero X
      funext i
      exact (h i).trans (zero_apply i).symm
    obtain ⟨i, hi⟩ := nz
    obtain ⟨⟨e⟩, _⟩ := mono_lift (X := X) (i := i) _ hi
    have : Simple (X i) := by
      constructor
      intro Y f mf
      constructor
      · intro iso z
        apply hi
        exact (IsIso.inv_hom_id f).symm.trans
          ((congrArg (fun g => inv f ≫ g) z).trans comp_zero)
      · intro nf
        exact (mono_lift (X := X) (i := i) f nf).2
    let s := SimpleClass.of (X i)
    have p : point i s.rep ≅ point i (X i) := by
      apply Pi.isoMk
      intro j
      by_cases h : j = i
      · subst j
        exact pointIso i s.rep ≪≫ SimpleClass.repOfIso (X i) ≪≫ (pointIso i (X i)).symm
      · exact (pointZero i s.rep h).iso (pointZero i (X i) h)
    exact ⟨⟨i,s⟩, (SimpleClass.of_eq_iff.mpr ⟨p ≪≫ e⟩).trans t.of_rep⟩

/-- Ranks add under finite products, including the empty product. -/
theorem card_simpleClass_pi [Fintype I] (D : I → Type u) [∀ i, Category.{v} (D i)]
    [∀ i, HasZeroObject (D i)] [∀ i, HasZeroMorphisms (D i)]
    [HasZeroMorphisms (∀ i, D i)] [∀ i, Finite (SimpleClass (D i))] :
    Nat.card (SimpleClass (∀ i, D i)) = ∑ i, Nat.card (SimpleClass (D i)) :=
  (Nat.card_congr (simpleClassPiEquiv D).symm).trans Nat.card_sigma

/-- A product of n copies of a rank-one fusion category has n simple classes. -/
theorem card_simpleClass_fin (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [FusionCategory k C] [Subsingleton (SimpleClass C)] (n : ℕ)
    [HasZeroMorphisms (Fin n → C)] : Nat.card (SimpleClass (Fin n → C)) = n := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  have h : Nat.card (SimpleClass C) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨SimpleClass.of (𝟙_ C)⟩⟩
  rw [card_simpleClass_pi (fun _ : Fin n => C)]
  simp [h]

end Products

end CatLib.TwoCategory.TwoVect
