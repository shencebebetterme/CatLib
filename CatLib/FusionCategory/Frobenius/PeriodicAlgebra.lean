/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:35:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TailShift

/-! # A finite algebra from a periodic graded tail

For the last contradiction in Proposition 2.3 one homogeneous component
suffices. Iterate the shift by a positive multiple `a` of its period with
`a` beyond the start of the tail. Multiplication followed by the inverse
shift `Q (2a) ≅ Q a` gives an epic associative multiplication on `Q a`.
Associativity uses both module laws of the shift, and braided commutativity
passes directly from the original algebra. This avoids a quotient in the
ind-category by restricting to one residue class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory BraidedCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace GradedColumn
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
  {Q : ℕ → C} {P : Algebra Q} {t a b : ℕ}

namespace TailShift

theorem cast (T : TailShift P t a) (i j : ℕ) (e : i = j) (hi : t ≤ i) :
    eqToHom (congrArg Q e) ≫ (T.app j (by omega)).hom =
      (T.app i hi).hom ≫ eqToHom (congrArg Q (congrArg (· + a) e)) := by
  subst j
  simp

/-- Compose two homogeneous shifts on the same tail. -/
def add (T : TailShift P t a) (S : TailShift P t b) : TailShift P t (a+b) where
  app n hn := T.app n hn ≪≫ S.app (n+a) (by omega) ≪≫ eqToIso (congrArg Q (Nat.add_assoc n a b))
  right n hn s := by
    have mul_cast (i j : ℕ) (e : i = j) :
        eqToHom (congrArg Q e) ▷ Q s ≫ P.mul j s =
          P.mul i s ≫ eqToHom (congrArg Q (congrArg (· + s) e)) := by
      subst j
      simp
    simp only [Iso.trans_hom, eqToIso.hom, comp_whiskerRight, Category.assoc]
    rw [mul_cast _ _ (Nat.add_assoc n a b), reassoc_of% (S.right _ _ s),
      reassoc_of% (T.right n hn s),
      reassoc_of% (S.cast _ _ (show n+s+a = n+a+s by omega) (by omega))]
    simp only [eqToHom_trans]

/-- Every positive multiple of a shift degree is a shift degree. -/
theorem multiple (T : TailShift P t a) (r : ℕ) (hr : 0 < r) :
    Nonempty (TailShift P t (r*a)) := by
  induction r, hr using Nat.le_induction with
  | base => change Nonempty (TailShift P t (1*a)); rw [one_mul]; exact ⟨T⟩
  | succ r _ ih =>
    rw [Nat.succ_mul]
    exact ⟨ih.some.add T⟩

variable (T : TailShift P t a) (ha : t ≤ a)

/-- Fold the product of two degree-`a` terms back into degree `a`. -/
def mul : Q a ⊗ Q a ⟶ Q a :=
  P.mul a a ≫ (T.app a ha).inv

instance epi_mul [Epi (P.mul a a)] : Epi (T.mul ha) :=
  inferInstanceAs (Epi (P.mul a a ≫ (T.app a ha).inv))

@[reassoc (attr := simp)]
theorem mul_app : T.mul ha ≫ (T.app a ha).hom = P.mul a a := by
  rw [mul, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Both bracketings become the original triple product after two shifts. -/
theorem mul_assoc :
    T.mul ha ▷ Q a ≫ T.mul ha = (α_ (Q a) (Q a) (Q a)).hom ≫ Q a ◁ T.mul ha ≫ T.mul ha := by
  let e := (T.app a ha).hom ≫ (T.app (a+a) (by omega)).hom ≫ eqToHom (congrArg Q (Nat.add_assoc a a a))
  apply (cancel_mono e).mp
  have right := T.right a ha a
  rw [eqToHom_refl, Category.comp_id] at right
  simp only [e, Category.assoc, mul_app_assoc]
  conv_rhs => rw [← T.left a ha a, ← whiskerLeft_comp_assoc, mul_app]
  rw [← Category.assoc (P.mul a a), ← right, Category.assoc, ← comp_whiskerRight_assoc,
    mul_app, P.assoc]

theorem mul_braided : (β_ (Q a) (Q a)).hom ≫ T.mul ha = T.mul ha := by
  rw [mul, ← Category.assoc, P.braid, eqToHom_refl, Category.comp_id]

end TailShift

/-- A nonzero homogeneous component of positive degree is itself a
finite braided commutative algebra with epic product. -/
theorem exists_periodic_algebra (P : Algebra Q) (hq : ∀ n, ¬ IsZero (Q n))
    (tails : GeneratesTails P) (epi : ∀ a b, Epi (P.mul a b)) :
    ∃ (n : ℕ) (μ : Q n ⊗ Q n ⟶ Q n), 0 < n ∧ Epi μ ∧
      μ ▷ Q n ≫ μ = (α_ _ _ _).hom ≫ Q n ◁ μ ≫ μ ∧ (β_ _ _).hom ≫ μ = μ := by
  obtain ⟨t, h, ht, hh, ⟨T⟩⟩ := exists_tailShift P hq tails
  obtain ⟨S⟩ := T.multiple t ht
  have le : t ≤ t*h := Nat.le_mul_of_pos_right t hh
  exact ⟨_, S.mul le, Nat.mul_pos ht hh, inferInstance, S.mul_assoc le, S.mul_braided le⟩

/-- The braided commutative special case of Lemma 2.2. -/
def FiniteInvariantProperty (C : Type*) [Category* C] [FusionCategory ℂ C] [BraidedCategory C] : Prop :=
  ∀ (X : C) (μ : X ⊗ X ⟶ X), ¬ IsZero X → Epi μ →
    μ ▷ X ≫ μ = (α_ _ _ _).hom ≫ X ◁ μ ≫ μ → (β_ _ _).hom ≫ μ = μ →
    ∃ f : 𝟙_ C ⟶ X, f ≠ 0

/-- Apply Lemma 2.2 to the folded multiplication. -/
theorem exists_positive_invariant (P : Algebra Q) (hq : ∀ n, ¬ IsZero (Q n))
    (tails : GeneratesTails P) (epi : ∀ a b, Epi (P.mul a b))
    (lemma22 : FiniteInvariantProperty C) :
    ∃ (n : ℕ) (f : 𝟙_ C ⟶ Q n), 0 < n ∧ f ≠ 0 := by
  obtain ⟨n, μ, hn, ep, assoc, braid⟩ := exists_periodic_algebra P hq tails epi
  obtain ⟨f, hf⟩ := lemma22 _ μ (hq n) ep assoc braid
  exact ⟨n, f, hn, hf⟩

/-- A positive invariant of a quotient lifts by projectivity of the unit. -/
theorem invariant_of_quotient {R : ℕ → C} (P : Algebra R)
    (q : ∀ n, Q n ⟶ R n) (he : ∀ n, Epi (q n))
    (hr : ∀ n, ¬ IsZero (R n)) (tails : GeneratesTails P) (epi : ∀ a b, Epi (P.mul a b))
    (lemma22 : FiniteInvariantProperty C) :
    ∃ (n : ℕ) (f : 𝟙_ C ⟶ Q n), 0 < n ∧ f ≠ 0 := by
  obtain ⟨n, f, hn, hf⟩ := exists_positive_invariant P hr tails epi lemma22
  let := FusionCategory.projective ℂ (𝟙_ C)
  refine ⟨n, Projective.factorThru f (q n), hn, fun hz => hf ?_⟩
  rw [← Projective.factorThru_comp f (q n), hz, zero_comp]

end GradedColumn

end CatLib.Frobenius
