/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:09:28 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.DiagonalWeight
public import Mathlib.LinearAlgebra.Trace

/-! # Trace growth on balanced test objects -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k : Type} [Field k] {t : k} {σ : Option k} {l m : List Bool}
local notation "w" => word t σ
local notation "M" => Matching (dualColor σ)

/-- In a signed presentation we use only the positive strand. -/
def Canonical (σ : Option k) (l : List Bool) : Prop := σ.isSome → ∀ x ∈ l, x = true

omit [Field k] in
theorem Canonical.append (hl : Canonical σ l) (hm : Canonical σ m) :
    Canonical σ (l ++ m) := by
  intro e x hx
  exact (List.mem_append.mp hx).elim (hl e x) (hm e x)

omit [Field k] in
theorem canonical_balanced (σ : Option k) (n : ℕ) :
    Canonical σ (balanced (dualColor σ) n) := by
  cases σ with
  | none => simp [Canonical]
  | some s =>
    simp only [Canonical,balanced,dualColor,Option.isSome_some,ite_true]
    intro _ x h
    exact (List.mem_replicate.mp h).2

omit [Field k] in
theorem canonical_prepend (σ : Option k) (a : Boundary) (h : Canonical σ l) :
    Canonical σ (prepend σ a l) := by
  induction a generalizing l with
  | up =>
    intro e x hx
    exact (List.mem_cons.mp hx).elim id (h e x)
  | down =>
    intro e x hx
    exact (List.mem_cons.mp hx).elim (fun f => by simp [f,dualColor,e]) (h e x)
  | empty => exact h
  | tensor _ _ i j => exact i (j h)

theorem Canonical.flatten_word (t : k) (h : Canonical σ l) :
    prepend σ (word t σ l).boundary [] = l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have v := ih (fun e x hx => h e x (.tail _ hx))
    cases y with
    | true =>
      change true :: prepend σ (word t σ l).boundary [] = true :: l
      rw [v]
    | false =>
      cases σ with
      | none =>
        change false :: prepend none (word t none l).boundary [] = false :: l
        rw [v]
      | some s => exact (Bool.false_ne_true (h rfl false (.head _))).elim

theorem canonical_cups (t : k) (h : Canonical σ l) : cups t σ l = ⊤ := by
  have e := cups_top (word t σ l)
  rw [h.flatten_word t] at e
  exact e

def cupBasis (t : k) (s : Standard σ) (h : Canonical σ l) :
    Module.Basis (Matching (dualColor σ) l) k (𝟙_ (Word t σ) ⟶ word t σ l) :=
  Module.Basis.mk (Matching.independent t σ l s) (canonical_cups t h).ge

theorem cupBasis_apply (s : Standard σ) (h : Canonical σ l) (a : M l) :
    cupBasis t s h a = a.value t σ :=
  Module.Basis.mk_apply _ _ _

theorem cupBasis_coord (s : Standard σ) (h : Canonical σ l) (a : M l) :
    (cupBasis t s h).coord a = coefficient t σ a := by
  classical
  apply (cupBasis t s h).ext
  intro b
  rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply, cupBasis_apply, coefficient_value t s]

theorem trace_matching (s : Standard σ) (h : Canonical σ l)
    (f : w l ⟶ w l) :
    LinearMap.trace k _ (Linear.rightComp k (𝟙_ _) f) =
      ∑ a : M l, coefficient t σ a (a.value t σ ≫ f) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k (cupBasis t s h), Matrix.trace]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,← Module.Basis.coord_apply,
    cupBasis_coord, cupBasis_apply]
  rfl

theorem trace_testWord (s : Standard σ) (h : Canonical σ l) {X : Word t σ} (p : X ⟶ X) :
    LinearMap.trace k _ (Linear.rightComp k (testWord t σ l) p) =
      Weight.total (diagonalWeight p) l := by
  let e := testEquiv l X
  have eq : e.conj (Linear.rightComp k (testWord t σ l) p) =
      Linear.rightComp k (𝟙_ _) (onSuffix (flatEnd p) l) := by
    apply LinearMap.ext
    intro a
    change testEquiv l X ((testEquiv l X).symm a ≫ p) = _
    rw [testEquiv_natural, LinearEquiv.apply_symm_apply]
    rfl
  rw [← LinearMap.trace_conj' _ e, eq,
    trace_matching s (h.append (canonical_prepend σ _ (by simp [Canonical])))]
  rfl

/-- Test against the dual of a row containing n complementary pairs. -/
abbrev probe (t : k) (σ : Option k) (n : ℕ) :=
  testWord t σ (balanced (dualColor σ) n)

theorem polynomial_trace [CharZero k] (s : Standard σ) {X : Word t σ} (p : X ⟶ X) :
    PolynomialSequence (fun n =>
      LinearMap.trace k _ (Linear.rightComp k (probe t σ n) p) /
        (matchingCount (dualColor σ) n : k)) := by
  simp_rw [probe, trace_testWord s (canonical_balanced σ _)]
  exact Weight.polynomial_total _ (diagonalWeight_stable s p)

end CatLib.OrientedBrauer
