/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:22:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColumnStages
public import CatLib.FusionCategory.Frobenius.InvariantQuotient
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The finite stages of a graded free-column map

At stage `n` keep all degrees up to `nD`, where `D` bounds the degrees of
the columns. Associativity and braided commutativity prove the local
exchange identity between three consecutive stages. Thus Lemma 2.1
applies to this sequence without a monoidal ind-completion.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory BraidedCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts

namespace GradedColumn

section General
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D E F J U V W : C}

/-- A homogeneous free extension uses one component of multiplication. -/
def extend (m : A ⊗ E ⟶ F) (g : V ⟶ U ⊗ A) : V ⊗ E ⟶ U ⊗ F :=
  g ▷ E ≫ (α_ U A E).hom ≫ U ◁ m

def free (m : A ⊗ E ⟶ F) (v : 𝟙_ C ⟶ V ⊗ A) : E ⟶ V ⊗ F :=
  (λ_ E).inv ≫ extend m v

theorem free_comp (m : A ⊗ E ⟶ F) (v : 𝟙_ C ⟶ V ⊗ A) (t : F ⟶ D) :
    free m v ≫ V ◁ t = free (m ≫ t) v := by
  simp [free, extend, whiskerLeft_comp]

theorem extend_comp (m : A ⊗ E ⟶ F) (g : V ⟶ U ⊗ A) (t : U ⟶ W) :
    extend m g ≫ t ▷ F = extend m (g ≫ t ▷ A) := by
  rw [extend, extend, Category.assoc, Category.assoc, whisker_exchange,
    comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]

theorem extend_extend (m : B ⊗ A ⟶ D) (p : A ⊗ E ⟶ F) (q : B ⊗ F ⟶ J) (r : D ⊗ E ⟶ J)
    (assoc : m ▷ E ≫ r = (α_ B A E).hom ≫ B ◁ p ≫ q)
    (f : W ⟶ V ⊗ A) (g : V ⟶ U ⊗ B) :
    extend r (f ≫ extend m g) = extend p f ≫ extend q g := by
  unfold extend
  calc
    _ = f ▷ E ≫ g ▷ A ▷ E ≫ (α_ U B A).hom ▷ E ≫ (α_ U (B ⊗ A) E).hom ≫
        U ◁ (m ▷ E ≫ r) := by monoidal
    _ = _ := by
      rw [assoc]
      simp only [Category.assoc]
      rw [whisker_exchange_assoc]
      monoidal

/-- Multiply two columns, with the second coefficient on the left. -/
def star (m : B ⊗ A ⟶ D) (v : 𝟙_ C ⟶ V ⊗ A) (u : 𝟙_ C ⟶ U ⊗ B) :
    𝟙_ C ⟶ (V ⊗ U) ⊗ D :=
  v ≫ extend m (FreeColumn.insert u V)

theorem free_star (m : B ⊗ A ⟶ D) (p : A ⊗ E ⟶ F) (q : B ⊗ F ⟶ J) (r : D ⊗ E ⟶ J)
    (assoc : m ▷ E ≫ r = (α_ B A E).hom ≫ B ◁ p ≫ q)
    (v : 𝟙_ C ⟶ V ⊗ A) (u : 𝟙_ C ⟶ U ⊗ B) :
    free r (star m v u) = free p v ≫ V ◁ free q u ≫ (α_ V U J).inv := by
  rw [free, star, extend_extend m p q r assoc, ← Category.assoc]
  exact congrArg (fun t => free p v ≫ t) (by unfold free extend FreeColumn.insert; monoidal)

variable [BraidedCategory C]

/-- The hexagon and naturality at a column interchange the two columns. -/
theorem star_cross (m : A ⊗ B ⟶ D) (v : 𝟙_ C ⟶ V ⊗ A) (u : 𝟙_ C ⟶ U ⊗ B) :
    star ((β_ B A).hom ≫ m) v u ≫ (β_ U V).inv ▷ D = star m u v := by
  have h := braiding_naturality_right B v
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  have h' := congrArg (fun g => (ρ_ B).inv ≫ g ≫ (α_ V A B).hom ≫ V ◁ m) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp] at h'
  have right : star m u v = u ≫ U ◁ ((λ_ B).inv ≫ extend m v) ≫ (α_ U V D).inv := by
    unfold star extend FreeColumn.insert
    monoidal
  rw [star, Category.assoc, extend_comp, FreeColumn.insert_braiding_inv, right, extend, extend, ← h']
  calc
    _ = v ≫ (λ_ (V ⊗ A)).inv ≫ u ▷ (V ⊗ A) ≫ (α_ U B (V ⊗ A)).hom ≫
        U ◁ ((α_ B V A).inv ≫ (β_ B V).hom ▷ A ≫ (α_ V B A).hom ≫ V ◁ ((β_ B A).hom ≫ m)) ≫
        (α_ U V D).inv := by monoidal
    _ = _ := by
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, unitors_inv_equal,
        ← rightUnitor_inv_naturality_assoc]
      monoidal

/-- Attach a spectator coefficient to the two-column crossing. The two
associativity diagrams may use different intermediate objects. -/
theorem free_cross {G : C} (m : A ⊗ B ⟶ D)
    (p : A ⊗ E ⟶ F) (q : B ⊗ F ⟶ J) (s : B ⊗ E ⟶ G) (t : A ⊗ G ⟶ J) (r : D ⊗ E ⟶ J)
    (h₁ : ((β_ B A).hom ≫ m) ▷ E ≫ r = (α_ B A E).hom ≫ B ◁ p ≫ q)
    (h₂ : m ▷ E ≫ r = (α_ A B E).hom ≫ A ◁ s ≫ t)
    (v : 𝟙_ C ⟶ U ⊗ A) (u : 𝟙_ C ⟶ U ⊗ B) :
    free p v ≫ U ◁ free q u ≫ (α_ U U J).inv ≫ (β_ U U).inv ▷ J =
      free s u ≫ U ◁ free t v ≫ (α_ U U J).inv := by
  rw [← Category.assoc _ (α_ U U J).inv, ← Category.assoc, ← free_star _ _ _ _ h₁,
    ← free_star _ _ _ _ h₂, free, Category.assoc, extend_comp, star_cross]
  rfl

end General

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {Q : ℕ → C}

/-- Only associative and braided commutative multiplication is needed. -/
structure Algebra (Q : ℕ → C) where
  mul (a b : ℕ) : Q a ⊗ Q b ⟶ Q (a+b)
  assoc (a b c : ℕ) :
    mul a b ▷ Q c ≫ mul (a+b) c ≫ eqToHom (congrArg Q (Nat.add_assoc a b c)) =
      (α_ (Q a) (Q b) (Q c)).hom ≫ Q a ◁ mul b c ≫ mul a (b+c)
  braid (a b : ℕ) :
    (β_ (Q a) (Q b)).hom ≫ mul b a = mul a b ≫ eqToHom (congrArg Q (Nat.add_comm a b))

namespace Algebra
variable (P : Algebra Q) {U : C}

/-- Compare the shifted products after the canonical change of total degree. -/
theorem cross {J : C} {a b c : ℕ} (v : 𝟙_ C ⟶ U ⊗ Q a) (u : 𝟙_ C ⟶ U ⊗ Q b)
    (p : Q (b+(a+c)) ⟶ J) (q : Q (a+(b+c)) ⟶ J)
    (h : p = eqToHom (congrArg Q (show b+(a+c) = a+(b+c) by omega)) ≫ q) :
    free (P.mul a c) v ≫ U ◁ free (P.mul b (a+c) ≫ p) u ≫ (α_ U U J).inv ≫ (β_ U U).inv ▷ J =
      free (P.mul b c) u ≫ U ◁ free (P.mul a (b+c) ≫ q) v ≫ (α_ U U J).inv := by
  apply free_cross (P.mul a b) _ _ _ _ (P.mul (a+b) c ≫
    eqToHom (congrArg Q (Nat.add_assoc a b c)) ≫ q)
  · rw [P.braid b a]
    have cast (i j : ℕ) (e : i = j) :
        eqToHom (congrArg Q e) ▷ Q c ≫ P.mul j c =
          P.mul i c ≫ eqToHom (congrArg Q (congrArg (· + c) e)) := by
      subst j
      simp
    rw [comp_whiskerRight, Category.assoc, reassoc_of% (cast _ _ (Nat.add_comm b a)),
      ← reassoc_of% (P.assoc b a c), h]
    simp only [eqToHom_trans_assoc]
  · exact (reassoc_of% (P.assoc a b c)) q

end Algebra

section Stages
variable [Abelian C]

/-- Cumulative finite truncation through degree `nD`. -/
def stage (Q : ℕ → C) (D n : ℕ) : C := ⨁ fun j : Fin (n*D+1) => Q j.val

abbrev incl (Q : ℕ → C) (D n j : ℕ) (hj : j ≤ n*D) : Q j ⟶ stage Q D n :=
  biproduct.ι (fun i : Fin (n*D+1) => Q i.val) ⟨j, Nat.lt_succ_of_le hj⟩

omit [MonoidalCategory C] [BraidedCategory C] in
theorem incl_cast (D n i j : ℕ) (hi : i ≤ n*D) (hj : j ≤ n*D) (e : i = j) :
    incl Q D n i hi = eqToHom (congrArg Q e) ≫ incl Q D n j hj := by
  subst j
  simp

theorem next_bound {D a j n : ℕ} (ha : a ≤ D) (hj : j ≤ n*D) :
    a+j ≤ (n+1)*D := by rw [Nat.succ_mul]; omega

namespace Algebra

variable (P : Algebra Q) {D : ℕ} {U : C}

/-- The free extension of one column on the finite truncation. -/
def trunc {a : ℕ} (ha : a ≤ D) (v : 𝟙_ C ⟶ U ⊗ Q a) (n : ℕ) :
    stage Q D n ⟶ U ⊗ stage Q D (n+1) :=
  biproduct.desc (f := fun j : Fin (n*D+1) => Q j.val) fun j =>
    free (P.mul a j.val) v ≫ U ◁ incl Q D (n+1) (a+j.val) (next_bound ha (Nat.le_of_lt_succ j.isLt))

@[reassoc]
theorem incl_trunc {a : ℕ} (ha : a ≤ D) (v : 𝟙_ C ⟶ U ⊗ Q a) (n j : ℕ) (hj : j ≤ n*D) :
    incl Q D n j hj ≫ P.trunc ha v n =
      free (P.mul a j) v ≫ U ◁ incl Q D (n+1) (a+j) (next_bound ha hj) := by
  rw [incl, trunc, biproduct.ι_desc]

/-- Negative crossings exchange the maps between the finite stages. -/
theorem trunc_cross {a b : ℕ} (ha : a ≤ D) (hb : b ≤ D)
    (v : 𝟙_ C ⟶ U ⊗ Q a) (u : 𝟙_ C ⟶ U ⊗ Q b) (n : ℕ) :
    P.trunc ha v n ≫ U ◁ P.trunc hb u (n+1) ≫ (α_ U U _).inv ≫ (β_ U U).inv ▷ stage Q D (n+2) =
      P.trunc hb u n ≫ U ◁ P.trunc ha v (n+1) ≫ (α_ U U _).inv := by
  apply biproduct.hom_ext'
  intro j
  change incl Q D n j.val (Nat.le_of_lt_succ j.isLt) ≫ _ = incl Q D n j.val (Nat.le_of_lt_succ j.isLt) ≫ _
  rw [P.incl_trunc_assoc, P.incl_trunc_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, P.incl_trunc, P.incl_trunc,
    free_comp, free_comp]
  apply P.cross
  exact incl_cast _ _ _ _ _ _ (by omega)

end Algebra
end Stages

section Fusion
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {Q : ℕ → C} {U : C} {ι : Type*} [Fintype ι] (P : Algebra Q)
    (d : ι → ℕ) (u : ∀ i, 𝟙_ C ⟶ U ⊗ Q (d i)) {D : ℕ} (hd : ∀ i, d i ≤ D)

/-- The finite part of the free extension of a family of graded columns. -/
def family (n : ℕ) : (⨁ fun _ : ι => stage Q D n) ⟶ U ⊗ stage Q D (n+1) :=
  biproduct.desc fun i => P.trunc (hd i) (u i) n

/-- Lemma 2.1 for a graded algebra whose free extension is monic on all
finite stages. The stage sizes need not be bounded. -/
theorem card_le_of_trunc (hq : ¬ IsZero (Q 0))
    (hm : ∀ n, Mono (family P d u hd n)) :
    (Fintype.card ι : ℝ) ≤ fusionFPDim ℂ U := by
  apply ColumnStages.card_le (A := stage Q D) (fun n i => P.trunc (hd i) (u i) n) _ _ hm
  · intro h
    exact hq (IsZero.of_mono_eq_zero (incl Q D 0 0 (by omega)) (h.eq_zero_of_tgt _))
  · intro n i j
    exact P.trunc_cross _ _ _ _ _

end Fusion

/-- The genuine quotient by positive invariants satisfies the hypotheses. -/
def positive (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] (X : C) : Algebra (BraidCoinvariants.positiveQuotient k X) where
  mul := BraidCoinvariants.quotientMul k X
  assoc := BraidCoinvariants.quotientMul_assoc k X
  braid := BraidCoinvariants.quotientMul_braiding k X

end GradedColumn

end CatLib.Frobenius
