/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:08:40 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Five.Vertices
public import CatLib.FusionCategory.Grothendieck.ConjugateRealization
public import CatLib.FusionCategory.Grothendieck.MarkingInvariant
public import CatLib.NumberTheory.PrimitiveRootCount
import Mathlib.Tactic.LinearCombination

/-!
# Recognition by a binary associator phase

A gauge invariant of associators which is insensitive to admissible
relabelings detects ordinary tensor equivalence. Its completeness for
unital gauges gives a stronger converse with every label prescribed.
The invariant commutes with conjugation. Opposite phases certify the
entire list of tensor classes. When the square is minus one the second
model is obtained by complex conjugation.
-/

@[expose] public section
noncomputable section
namespace FSymbol.Five
open CategoryTheory MonoidalCategory CatLib
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

structure BinaryPhase {t : FusionTable 5} {d : Label → Label} (law : t.Laws 0 d) (δ : ℂ := -1) where
  free : ∀ a b c, t a b c ≤ 1
  phase : Symbol → ℂ
  square : ∀ P : Solution t, phase P.F ^ 2 = δ
  gauge_iff : ∀ P Q : Solution t, phase P.F = phase Q.F ↔
    ∃ g h : Gauge, UnitalGauge 0 g ∧ UnitalGauge 0 h ∧ gauge g P.F = gauge h Q.F
  relabel : ∀ (P Q : Solution t) (p : Equiv.Perm Label) (g : Gauge),
    (∀ a b c, allows t a b c ↔ allows t (p a) (p b) (p c)) →
    P.F = gauge g (fun a b c d x y => Q.F (p a) (p b) (p c) (p d) (p x) (p y)) →
    phase P.F = phase Q.F
  map : ∀ (F : Symbol) (σ : ℂ ≃+* ℂ),
    phase (fun a b c d x y => σ (F a b c d x y)) = σ (phase F)

namespace BinaryPhase
universe u v
variable {t : FusionTable 5} {d : Label → Label} {law : t.Laws 0 d}

section
variable {δ : ℂ} (B : BinaryPhase law δ)

section Recognition
variable {X Y : Type*} [Category* X] [FusionCategory ℂ X] [Category* Y] [FusionCategory ℂ Y]

theorem phase_of_equivalence {e : Label ≃ SimpleClass X} {f : Label ≃ SimpleClass Y}
    (P : Vertices t e)
    (Q : Vertices t f) (E : X ≌ Y) [E.functor.Additive]
    [E.functor.Linear ℂ] [E.functor.Monoidal] :
    B.phase P.solution.F = B.phase Q.solution.F := by
  obtain ⟨p,g,m,r⟩ := P.of_equivalence Q E
  exact B.relabel _ _ p g m r

private theorem phase_identity {e f : Label ≃ SimpleClass X}
    (P : Vertices t e) (Q : Vertices t f) :
    B.phase P.solution.F = B.phase Q.solution.F := by
  let I : X ≌ X := CategoryTheory.Equivalence.refl
  let : I.functor.Additive := inferInstanceAs (𝟭 X).Additive
  let : I.functor.Linear ℂ := inferInstanceAs ((𝟭 X).Linear ℂ)
  let : I.functor.Monoidal := inferInstanceAs (𝟭 X).Monoidal
  exact B.phase_of_equivalence P Q I

variable (e : Label ≃ SimpleClass X) (he : categoryTable ℂ e = t)
    (f : Label ≃ SimpleClass Y) (hf : categoryTable ℂ f = t)

def vertices : Vertices t e :=
  (Vertices.exists_of_table law B.free he).some

/-- Read the invariant using any choice of normalized trivalent bases. -/
def parameter := B.phase (B.vertices e he).solution.F

theorem parameter_sq : B.parameter e he ^ 2 = δ :=
  B.square (B.vertices e he).solution

theorem parameter_eq (P : Vertices t e) :
    B.parameter e he = B.phase P.solution.F :=
  B.phase_identity (B.vertices e he) P

theorem tensor_marked_iff :
    (∃ E : X ≌ Y, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
      ∀ i, Nonempty (E.functor.obj (e i).rep ≅ (f i).rep)) ↔
      B.parameter e he = B.parameter f hf := by
  constructor
  · rintro ⟨E,l,⟨m⟩,_⟩
    let := E.functor.additive_of_preserves_binary_products
    exact B.phase_of_equivalence (B.vertices e he) (B.vertices f hf) E
  · intro h
    exact (B.vertices e he).marked_equivalence (B.vertices f hf) ((B.gauge_iff _ _).mp h)

theorem tensor_iff : TensorCategory.IsTensorEquivalent ℂ X Y ↔
    B.parameter e he = B.parameter f hf := by
  rw [TensorCategory.isTensorEquivalent_iff]
  constructor
  · rintro ⟨E,m,a,l⟩
    exact B.phase_of_equivalence (B.vertices e he) (B.vertices f hf) E
  · intro h
    obtain ⟨E,l,⟨m⟩,_⟩ := (B.tensor_marked_iff e he f hf).mpr h
    exact ⟨E,m,E.functor.additive_of_preserves_binary_products,l⟩

theorem parameter_independent (g : Label ≃ SimpleClass X)
    (hg : categoryTable ℂ g = t) :
    B.parameter e he = B.parameter g hg :=
  B.phase_identity (B.vertices e he) (B.vertices g hg)

theorem parameter_conjugate (σ : ℂ ≃+* ℂ) :
    let a := B.parameter e he
    let h := (conjugate_categoryTable σ e).trans he
    letI := FusionCategory.conjugate (C:=X) σ
    B.parameter e h = σ a := by
  let P := B.vertices e he
  let Q := P.conjugate σ
  have u := (conjugate_categoryTable σ e).trans he
  have m := B.map P.solution.F σ
  let := FusionCategory.conjugate (C:=X) σ
  exact (B.parameter_eq e u Q).trans m

end Recognition

variable (P Q : FusionTable.Realization.{u,v,0} ℂ law)

def tensorInvariant := B.parameter P.labels P.table_eq

theorem tensorInvariant_conjugate (σ : ℂ ≃+* ℂ) :
    B.tensorInvariant (P.conjugate σ) = σ (B.tensorInvariant P) :=
  B.parameter_conjugate P.labels P.table_eq σ

theorem tensorInvariant_sq : B.tensorInvariant P ^ 2 = δ :=
  B.parameter_sq P.labels P.table_eq

theorem tensor_rel_iff :
    (FusionTable.Realization.tensorSetoid ℂ law).r P Q ↔
      B.tensorInvariant P = B.tensorInvariant Q :=
  (FusionTable.Realization.tensorSetoid_iff P Q).trans (B.tensor_iff P.labels P.table_eq
    Q.labels Q.table_eq)

include B

theorem tensor_iff_based : (FusionTable.Realization.tensorSetoid ℂ law).r P Q ↔
    P.identification.BasedEquivalent Q.identification :=
  (B.tensor_rel_iff P Q).trans (B.tensor_marked_iff P.labels P.table_eq Q.labels Q.table_eq).symm

/-- Relabeling invariance lifts every symmetry to an actual tensor autoequivalence. -/
theorem labelHom_surjective : Function.Surjective P.labelHom :=
  FusionTable.Realization.labelHom_surjective_of_based B.tensor_iff_based P

/-- Opposite phases exhaust the two roots with the prescribed square. -/
theorem classification_of_opposite (hQ : B.tensorInvariant Q = - B.tensorInvariant P) :
    ClassifiedBy (FusionTable.Realization.tensorSetoid.{u,v,0} ℂ law) B.tensorInvariant
      (fun a => a ^ 2 = δ) where
  exists_iff a := by
    constructor
    · intro h
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((B.tensorInvariant_sq P).trans h.symm) with e|e
      · exact ⟨P,e⟩
      · exact ⟨Q,by rw [hQ,e,neg_neg]⟩
    · rintro ⟨Q,rfl⟩
      exact B.tensorInvariant_sq Q
  equiv_iff := B.tensor_rel_iff

/-- The same phase classifies realizations with prescribed simple labels. -/
theorem marked_classification_of_opposite (hQ : B.tensorInvariant Q = - B.tensorInvariant P) :
    ClassifiedBy (FusionTable.Realization.markedSetoid.{u,v,0} ℂ law) B.tensorInvariant
      (fun a => a ^ 2 = δ) :=
  (B.classification_of_opposite P Q hQ).withMarkings_iff.mpr B.labelHom_surjective

end

variable (B : BinaryPhase law)
variable (P Q : FusionTable.Realization.{u,v,0} ℂ law)

theorem tensorInvariant_star :
    B.tensorInvariant (P.conjugate starRingAut) = - B.tensorInvariant P := by
  rw [B.tensorInvariant_conjugate]
  rcases eq_or_eq_neg_of_sq_eq_sq _ Complex.I ((B.tensorInvariant_sq P).trans Complex.I_sq.symm)
    with e|e <;> simp [e]

include B

theorem not_equivalent_conjugate : ¬ (FusionTable.Realization.tensorSetoid ℂ law).r P
    (P.conjugate starRingAut) := by
  rw [B.tensor_rel_iff,B.tensorInvariant_star]
  intro e
  have z : B.tensorInvariant P = 0 := by linear_combination e / 2
  have h := B.tensorInvariant_sq P
  norm_num [z] at h

/-- Compare the phase in arbitrary object and morphism universes. -/
theorem parameter_or_conjugate {X : Type*} [Category* X] [FusionCategory ℂ X]
    (e : Label ≃ SimpleClass X) (he : categoryTable ℂ e = t) :
    B.parameter e he = B.tensorInvariant P ∨
    B.parameter e he = B.tensorInvariant (P.conjugate starRingAut) := by
  rw [B.tensorInvariant_star]
  exact eq_or_eq_neg_of_sq_eq_sq _ _ ((B.parameter_sq e he).trans (B.tensorInvariant_sq P).symm)

theorem tensor_models {X : Type*} [Category* X] [FusionCategory ℂ X]
    (e : Label ≃ SimpleClass X) (he : categoryTable ℂ e = t) :
    TensorCategory.IsTensorEquivalent ℂ X P.C ∨
    TensorCategory.IsTensorEquivalent ℂ X (P.conjugate starRingAut).C := by
  rw [B.tensor_iff e he P.labels P.table_eq,
    B.tensor_iff e he (P.conjugate starRingAut).labels (P.conjugate starRingAut).table_eq]
  exact B.parameter_or_conjugate P e he

/-- Any realization and its complex conjugate give the entire list. -/
theorem equivalent_or_conjugate :
    (FusionTable.Realization.tensorSetoid ℂ law).r Q P ∨
    (FusionTable.Realization.tensorSetoid ℂ law).r Q (P.conjugate starRingAut) := by
  rw [FusionTable.Realization.tensorSetoid_iff,FusionTable.Realization.tensorSetoid_iff]
  exact B.tensor_models P Q.labels Q.table_eq

include P

theorem tensor_classification :
    ClassifiedBy (FusionTable.Realization.tensorSetoid.{u,v,0} ℂ law) B.tensorInvariant
      (fun a => a ^ 2 = -1) :=
  B.classification_of_opposite P (P.conjugate starRingAut) (B.tensorInvariant_star P)

theorem card_tensor :
    Nat.card (Quotient (FusionTable.Realization.tensorSetoid.{u,v,0} ℂ law)) = 2 :=
  (Nat.card_congr (B.tensor_classification P).classesEquiv).trans
    (Complex.natCard_pow_eq 2 (by norm_num))

end BinaryPhase
end FSymbol.Five
