/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:34:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PureMotion

/-! # Moving a single mark gives a normal subgroup

The inverse conjugation follows from the same five-point relation.
The correction factors are motions at the two endpoints of the
conjugating chord, hence are fixed under that conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Motion
open OrderedCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {I : Type*} {n : ℕ} (w : Fin n → I)
local notation "F" => Fin (n+1)
local notation "T" => chord w

def Gap (p q : Fin (n+1)) : Prop :=
  (p < q ∧ ∀ x, x ≤ p ∨ q ≤ x) ∨ (q < p ∧ ∀ x, x ≤ p ∧ q ≤ x)

def step (p q i : Fin (n+1)) := chord w i p * (chord w i q)⁻¹

def moving (p q : Fin (n+1)) : Subgroup (Pure w) :=
  Subgroup.closure (Set.range (step w p q))

variable {p q : Fin (n+1)}
local notation "D" => step w p q
local notation "N" => moving w p q

theorem member (i : F) : D i ∈ N := Subgroup.subset_closure (Set.mem_range_self _)

private def FixedMotion (a b : Pure w) (H : Subgroup (Pure w)) : Prop :=
  a * b * a⁻¹ ∈ H ∧ a⁻¹ * b * a ∈ H

private theorem fixed {x y i : F} (a : Apart x y i p) (b : Apart x y i q) :
    FixedMotion w (T x y) (D i) N := by
  have c : Commute (T x y) (D i) :=
    (separated w a).mul_right (separated w b).inv_right
  unfold FixedMotion
  rw [c.eq,c.inv_left.eq,mul_inv_cancel_right,inv_mul_cancel_right,and_self]
  exact member w i

variable (gap : Gap p q)
include gap

private theorem endpoint (x i : F) :
    FixedMotion w (T x p) (D i) N ∧ FixedMotion w (T x q) (D i) N := by
  have aux {a b c : Pure w} (h : a = c*b) (hc : c ∈ N) (e : Commute c b)
      (f : FixedMotion w b (D i) N) : FixedMotion w a (D i) N := by
    subst a
    refine ⟨?_,?_⟩
    · rw [show c*b*D i*(c*b)⁻¹ = c*(b*D i*b⁻¹)*c⁻¹ by group]
      exact (N).mul_mem ((N).mul_mem hc f.1) ((N).inv_mem hc)
    rw [e.eq,show (b*c)⁻¹*D i*(b*c) = c⁻¹*(b⁻¹*D i*b)*c by group]
    exact (N).mul_mem ((N).mul_mem ((N).inv_mem hc) f.2) hc
  have a : D x * T x q = T x p := inv_mul_cancel_right _ _
  have c : Commute (T x p) (T x q) := separated w (by unfold Apart; grind)
  have opt : Apart x p i q ∨ Apart x q i p := by
    unfold Apart
    rcases gap with ⟨l,h⟩|⟨l,h⟩ <;> have := h x <;> have := h i <;> grind
  rcases opt with h|h
  · have m := fixed w (p := p) (q := q) (i := i) (by unfold Apart; grind : Apart x p i p) h
    exact ⟨m,aux (c := (D x)⁻¹) (by rw [← a,inv_mul_cancel_left]) ((N).inv_mem (member w x))
      ((Commute.refl _).mul_left c.symm.inv_left).inv_left m⟩
  have m := fixed w (p := p) (q := q) (i := i) h (by unfold Apart; grind)
  exact ⟨aux a.symm (member w x) (c.mul_left (Commute.refl _).inv_left) m,m⟩

omit gap in
private theorem crossing {x i y : F} (h : Circle x i y p q) :
    FixedMotion w (T x y) (D i) N := by
  have eq : T x y * D i * (T x y)⁻¹ = D x * (D y)⁻¹ * D i * (D x)⁻¹ * D y := by
    apply (cyclic w h).ratios
    all_goals apply separated w
    all_goals unfold Apart; unfold Circle at h; grind
  have u : Commute (T x y) (D x) := (separated w (by unfold Apart; grind)).mul_right
    (separated w (by unfold Apart; grind)).inv_right
  have v : Commute (T x y) (D y) := (separated w (by unfold Apart; grind)).mul_right
    (separated w (by unfold Apart; grind)).inv_right
  have inv : (T x y)⁻¹ * D i * T x y = D y * (D x)⁻¹ * D i * (D y)⁻¹ * D x := by
    apply mul_left_cancel (a := T x y)
    apply mul_right_cancel (b := (T x y)⁻¹)
    rw [mul_assoc (T x y) (D y * _ * _ * _ * _) _,
      show D y * (D x)⁻¹ * D i * (D y)⁻¹ * D x * (T x y)⁻¹ =
        (D y * (D x)⁻¹ * D i) * ((D y)⁻¹ * D x * (T x y)⁻¹) by group,
      ← (v.inv_right.mul_right u).inv_left.eq,
      show T x y * (D y * (D x)⁻¹ * D i * ((T x y)⁻¹ * ((D y)⁻¹ * D x))) =
        T x y * (D y * (D x)⁻¹) * D i * (T x y)⁻¹ * (D y)⁻¹ * D x by group,
      (v.mul_right u.inv_right).eq, mul_assoc (D y * (D x)⁻¹) (T x y),
      mul_assoc (D y * (D x)⁻¹) (T x y * D i),eq]
    group
  have m (a b : F) : D a * (D b)⁻¹ * D i * (D a)⁻¹ * D b ∈ N :=
    (N).mul_mem ((N).mul_mem ((N).mul_mem ((N).mul_mem (member _ _)
      ((N).inv_mem (member _ _))) (member _ _)) ((N).inv_mem (member _ _))) (member _ _)
  unfold FixedMotion
  rw [eq,inv]
  exact ⟨m x y,m y x⟩

private theorem conjugate {x y : F} (xy : x < y) (i : F) :
    FixedMotion w (T x y) (D i) N := by
  by_cases a : x = p ∨ x = q ∨ y = p ∨ y = q
  · rcases a with a|a|a|a
    · rw [a,swap]; exact (endpoint w gap y i).1
    · rw [a,swap]; exact (endpoint w gap y i).2
    · rw [a]; exact (endpoint w gap x i).1
    rw [a]; exact (endpoint w gap x i).2
  by_cases s : Apart x y i p ∧ Apart x y i q
  · exact fixed w s.1 s.2
  have h : Circle x i y p q ∨ Circle y i x p q := by
    unfold Apart at s
    rcases gap with ⟨l,h⟩|⟨l,h⟩
    · have o := h x
      have t := h i
      have u := h y
      have e : (x < i ∧ i < y ∧ y < p ∧ p < q) ∨ (p < q ∧ q < x ∧ x < i ∧ i < y) ∨
          (i < x ∧ x < p ∧ p < q ∧ q < y) ∨ (x < p ∧ p < q ∧ q < y ∧ y < i) := by
        grind (splits := 16)
      rcases e with e|e|e|e
      · exact .inl (.inl e)
      · exact .inl (.inr (.inr (.inr (.inl e))))
      · exact .inr (.inr (.inl e))
      exact .inr (.inr (.inr (.inl e)))
    have := h x
    have := h i
    have := h y
    exact .inl (.inr (.inr (.inr (.inr (by grind)))))
  rcases h with h|h
  · exact crossing w h
  rw [swap w x y]
  exact crossing w h

theorem normal : (moving w p q).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  apply generated
  intro x y xy
  have f : N ≤ (N).comap (MulAut.conj (T x y)).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact (conjugate w gap xy i).1
  have g : N ≤ (N).comap (MulAut.conj (T x y)⁻¹).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    change (T x y)⁻¹ * D i * ((T x y)⁻¹)⁻¹ ∈ N
    rw [inv_inv]
    exact (conjugate w gap xy i).2
  apply Subgroup.mem_normalizer_iff.mpr
  intro a
  refine ⟨fun h => f h,fun h => ?_⟩
  have t : (T x y)⁻¹ * (T x y*a*(T x y)⁻¹) * ((T x y)⁻¹)⁻¹ ∈ N := g h
  simpa only [inv_inv,inv_mul_cancel_left,inv_mul_cancel_right,mul_assoc,inv_mul_cancel,mul_one]
    using t

end CatLib.Frobenius.External.Motion
