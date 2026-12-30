/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:59:32 +08:00
-/
module

public import CatLib.FusionCategory.BraidedQuotientIndex
public import CatLib.FusionCategory.BraidedQuotientTowers
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! # Relative index and extension of comparison triangles

Precomposition on arrows into a weakly terminal quotient is surjective,
with every fiber of size the relative index. This identifies the injective
objects and computes the multiplicity of automorphisms relating two given
comparisons.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedQuotient
open CategoryTheory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

universe s u v w
variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [FusionCategory k C] [BraidedCategory C]
    {T P Q : BraidedQuotient.{s} k C}

/-- The fiber of precomposition is the set of comparisons between the
second stages, using their specified triangles over the first stage. -/
def Triangle.fiberEquiv (t : Triangle T P) (r : Triangle T Q) :
    {u : P ⟶ Q // t.hom ≫ u = r.hom} ≃ (t.tail ⟶ r.tail) := by
  let e : {u : P ⟶ Q // t.hom ≫ u = r.hom} ≃ (Under.mk t.hom ⟶ Under.mk r.hom) := {
    toFun f := Under.homMk f.val f.property
    invFun g := ⟨g.right,Under.w g⟩
    left_inv _ := rfl
    right_inv _ := Under.UnderMorphism.ext rfl }
  exact e.trans ((t.underIso.symm.homCongr r.underIso.symm).trans
    (T.underEquivalence.fullyFaithfulFunctor.homEquiv).symm)

variable [CharZero k]

/-- Any arrow between braided quotients is monic. The map on induced
algebras is already split monic on carriers. -/
instance (f : T ⟶ Q) : Mono f := by
  let H := induced k C ⋙ Mon.forget C
  have : IsSplitMono (H.map f) :=
    (induced_condensable (k := k) T.adj).splitMono ((induced k C).map f).hom
      (induced_condensable (k := k) Q.adj).not_isZero
  exact H.mono_of_mono_map (inferInstanceAs (Mono (H.map f)))

/-- The number of comparison arrows extending a fixed triangle is at
most the index of its second stage. -/
theorem card_fiber_le (f : T ⟶ P) (g : T ⟶ Q) :
    (Nat.card {u : P ⟶ Q // f ≫ u = g} : ℝ) ≤
      fusionGlobalFPDim (C := T.D) k / fusionGlobalFPDim (C := P.D) k := by
  induction f,g using Quotient.inductionOn₂ with
  | _ t r =>
    erw [Nat.card_congr (t.fiberEquiv r)]
    exact t.tail.card_hom_le r.tail

/-- For a weakly terminal target every fiber has cardinality equal to
the relative index, independently of the chosen comparison. -/
theorem card_fiber (h : IsWeaklyTerminalBraidedQuotient k Q.F) (f : T ⟶ P) (g : T ⟶ Q) :
    (Nat.card {u : P ⟶ Q // f ≫ u = g} : ℝ) =
      fusionGlobalFPDim (C := T.D) k / fusionGlobalFPDim (C := P.D) k := by
  induction f,g using Quotient.inductionOn₂ with
  | _ t r =>
    erw [Nat.card_congr (t.fiberEquiv r)]
    have w := r.dominant.weaklyTerminal_iff_identity.mpr (Q.dominant.weaklyTerminal_iff_identity.mp h)
    exact t.tail.card_hom (Q := r.tail) w

/-- Comparisons into a weakly terminal quotient extend along every arrow. -/
theorem precomp_surjective (h : IsWeaklyTerminalBraidedQuotient k Q.F) (f : T ⟶ P) :
    Function.Surjective (fun u : P ⟶ Q => f ≫ u) := by
  intro g
  have pos : 0 < (Nat.card {u : P ⟶ Q // f ≫ u = g} : ℝ) := by
    rw [card_fiber h f g]
    exact div_pos (zero_lt_one.trans_le (one_le_fusionGlobalFPDim k T.D))
      (zero_lt_one.trans_le (one_le_fusionGlobalFPDim k P.D))
  obtain ⟨u⟩ := (Nat.card_pos_iff.mp (Nat.cast_pos.mp pos)).1
  exact ⟨u.val,u.property⟩

/-- Postcomposition by automorphisms of the weakly terminal quotient is
transitive on comparisons from any given source. -/
theorem exists_post_automorphism (h : IsWeaklyTerminalBraidedQuotient k Q.F) (f g : T ⟶ Q) :
    ∃ e : Aut Q, f ≫ e.asIso.hom = g := by
  obtain ⟨u,hu⟩ := precomp_surjective h f g
  exact ⟨Q.endEquivAut u,hu⟩

/-- The number of automorphisms carrying one arrow to the other is the
relative index. For equal arrows this is a stabilizer formula. -/
theorem card_post_automorphism (h : IsWeaklyTerminalBraidedQuotient k Q.F) (f g : T ⟶ Q) :
    (Nat.card {e : Aut Q // f ≫ e.asIso.hom = g} : ℝ) =
      fusionGlobalFPDim (C := T.D) k / fusionGlobalFPDim (C := Q.D) k := by
  let e : {u : Q ⟶ Q // f ≫ u = g} ≃ {a : Aut Q // f ≫ a.asIso.hom = g} :=
    Q.endEquivAut.subtypeEquiv (fun _ => Iff.rfl)
  rw [← Nat.card_congr e]
  exact card_fiber h f g

/-- The extension property holds for weakly terminal targets of every size. -/
theorem injective_of_weaklyTerminal (h : IsWeaklyTerminalBraidedQuotient k Q.F) : Injective Q :=
  ⟨fun g f _ => precomp_surjective h f g⟩

/-- There exists a weakly terminal object in the natural universe of
module categories. -/
theorem exists_weaklyTerminal (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [FusionCategory k C] [BraidedCategory C] :
    ∃ Q : BraidedQuotient.{max u v} k C, IsWeaklyTerminalBraidedQuotient k Q.F := by
  obtain ⟨D,cat,fus,F,br,add,lin,h⟩ := IsWeaklyTerminalBraidedQuotient.exists k C
  exact ⟨ofFunctor (k := k) F h.dominant,h⟩

/-- Injective quotients are exactly the weakly terminal quotients. -/
theorem injective_iff (Q : BraidedQuotient.{max u v} k C) :
    Injective Q ↔ IsWeaklyTerminalBraidedQuotient k Q.F := by
  refine ⟨fun inj => ?_,injective_of_weaklyTerminal⟩
  obtain ⟨W,w⟩ := exists_weaklyTerminal k C
  have all := (weaklyTerminal_iff W).mp w
  obtain ⟨f⟩ := all Q
  obtain ⟨g,_⟩ := inj.factors (𝟙 Q) f
  exact (weaklyTerminal_iff Q).mpr fun T => ⟨(all T).some ≫ g⟩

instance : EnoughInjectives (BraidedQuotient.{max u v} k C) where
  presentation T := by
    obtain ⟨Q,h⟩ := exists_weaklyTerminal k C
    obtain ⟨f⟩ := (weaklyTerminal_iff Q).mp h T
    exact ⟨{ J := Q, injective := injective_of_weaklyTerminal h, f := f }⟩

/-- Every epimorphism of braided quotients is invertible. Indeed,
precomposition on arrows into an injective quotient is then bijective,
so it preserves the index. -/
instance : Balanced (BraidedQuotient.{max u v} k C) where
  isIso_of_mono_of_epi := by
    intro T P f _ _
    obtain ⟨Q,h⟩ := exists_weaklyTerminal k C
    have bij : Function.Bijective (fun u : P ⟶ Q => f ≫ u) :=
      ⟨fun _ _ e => (cancel_epi f).mp e,precomp_surjective h f⟩
    have d := congrArg (Nat.cast : ℕ → ℝ) (Nat.card_eq_of_bijective _ bij)
    have pos := zero_lt_one.trans_le (one_le_fusionGlobalFPDim k C)
    rw [P.card_hom h,T.card_hom h,div_eq_mul_inv,div_eq_mul_inv,mul_right_inj' pos.ne',inv_inj] at d
    induction f using Quotient.inductionOn with
    | _ t =>
      exact t.isIso_iff.mpr ((isEquivalence_iff_globalFPDim_of_dominant k t.U t.dominant).mpr d.symm)

/-- A weakly terminal quotient separates comparison arrows by
postcomposition, since every such arrow is monic. -/
theorem coseparator_of_weaklyTerminal (h : IsWeaklyTerminalBraidedQuotient k Q.F) :
    IsCoseparator Q := by
  apply (isCoseparator_def Q).mpr
  intro P R f g e
  obtain ⟨U,bu,au,lu,_,i,mi⟩ := h.factor R.dominant
  let t : Triangle R Q := ⟨U,i⟩
  exact (cancel_mono t.hom).mp (e t.hom)

/-- Weak terminality is also characterized by the coseparator property.
Together with injectivity this gives a faithful, isomorphism-detecting
contravariant functor with finite values. -/
theorem coseparator_iff (Q : BraidedQuotient.{max u v} k C) :
    IsCoseparator Q ↔ IsWeaklyTerminalBraidedQuotient k Q.F := by
  refine ⟨fun h => ?_,coseparator_of_weaklyTerminal⟩
  obtain ⟨W,w⟩ := exists_weaklyTerminal k C
  have all := (weaklyTerminal_iff W).mp w
  suffices hw : Nonempty (W ⟶ Q) from
    (weaklyTerminal_iff Q).mpr fun T => ⟨(all T).some ≫ hw.some⟩
  by_contra n
  obtain ⟨f⟩ := all Q
  have : Epi f := ⟨fun {_} g g' _ => h.def g g' fun u => (n ⟨g ≫ u⟩).elim⟩
  have := isIso_of_mono_of_epi f
  exact n ⟨inv f⟩

end CatLib.BraidedQuotient
