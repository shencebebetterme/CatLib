/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:17:51 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Pentagon

/-! # Normal form of Tambara–Yamagami associators

The labels are the elements of a finite abelian group `A` and one extra label `m`.
Starting with an arbitrary supported solution of the pentagon with no zero rows,
we rescale trivalent bases. The pentagons with one or two copies of `m` then
determine the scalar sectors. The three-`m` pentagons force the remaining block
to be `τ * χ(x,y)⁻¹`. The four-`m` equation enters through `pentagon_iff`.

Reference: Tambara and Yamagami, *Tensor categories with fusion rules of
self-duality for finite abelian groups*, J. Algebra 209 (1998), 692–707.
-/

@[expose] public section

namespace CatLib.TambaraYamagami

open Label Recoupling

variable {A k : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] [Field k]

/-- A system of associator matrices for `fusion`. The row condition only asks for
one nonzero entry for each path `(a ⊗ b → x, x ⊗ c → d)`. Invertibility suffices. -/
structure IsFusionSystem (F : FSymbol (Label A) k) : Prop where
  supported : ∀ a b c d x y, F a b c d x y ≠ 0 →
    fusion a b x ≠ 0 ∧ fusion x c d ≠ 0 ∧ fusion b c y ≠ 0 ∧ fusion a y d ≠ 0
  row : ∀ a b c d x, fusion a b x ≠ 0 → fusion x c d ≠ 0 → ∃ y, F a b c d x y ≠ 0
  pentagon : SatisfiesPentagon fusion F

namespace IsFusionSystem

local notation "m" => Label.duality
local notation "g" => Label.grp

variable {F : FSymbol (Label A) k} (h : IsFusionSystem F)
include h

/-- Rescaling trivalent bases by units preserves supported nonzero rows and the pentagon. -/
theorem gauge (u : Label A → Label A → Label A → kˣ) :
    IsFusionSystem (gaugeTransform u F) where
  supported a b c d x y hn := h.supported _ _ _ _ _ _ (right_ne_zero_of_mul hn)
  row a b c d x hx hd := by
    obtain ⟨y, hy⟩ := h.row a b c d x hx hd
    exact ⟨y, mul_ne_zero (Units.ne_zero _) hy⟩
  pentagon := (gaugeTransform_iff fusion u F).2 h.pentagon

/-- A unique admissible right path forces its coefficient to be nonzero. -/
theorem forced {a b c d x y : Label A} (hx : fusion a b x ≠ 0) (hd : fusion x c d ≠ 0)
    (only : ∀ z, fusion b c z ≠ 0 → fusion a z d ≠ 0 → z = y) : F a b c d x y ≠ 0 := by
  obtain ⟨z, hz⟩ := h.row a b c d x hx hd
  obtain ⟨_, _, h₁, h₂⟩ := h.supported _ _ _ _ _ _ hz
  rwa [← only z h₁ h₂]

/-- If only `u` can occur in the middle of the pentagon, its sum has a single term. -/
private theorem single (a b c d e p q r t u : Label A)
    (hp : fusion a b p ≠ 0) (hq : fusion p c q ≠ 0) (he : fusion q d e ≠ 0)
    (hr : fusion c d r ≠ 0) (ht : fusion b r t ≠ 0) (ha : fusion a t e ≠ 0)
    (only : ∀ z, fusion b c z ≠ 0 → fusion a z q ≠ 0 → fusion z d t ≠ 0 → z = u) :
    F p c d e q r * F a b r e p t = F a b c q p u * F a u d e q t * F b c d t u r := by
  rw [h.pentagon a b c d e p q r t hp hq he hr ht ha, Finset.sum_eq_single u]
  · intro z _ hne
    by_contra hn
    obtain ⟨_, _, hz, hq'⟩ := h.supported _ _ _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    exact hne (only z hz hq' (h.supported _ _ _ _ _ _ (right_ne_zero_of_mul hn)).2.1)
  · simp

/-- The basis-independent entry `F(a,m,b)` is a unit because it is the only
entry in a nonempty row. -/
def pairing (a b : A) : kˣ :=
  Units.mk0 (F (g a) m (g b) m m m)
    (h.forced (by simp) (by simp) (by intro z; cases z <;> simp))

/-- The scalar for `(a ⊗ b) ⊗ m ⟶ a ⊗ (b ⊗ m)`. -/
def leftEntry (a b : A) : kˣ :=
  Units.mk0 (F (g a) (g b) m m (g (a + b)) m)
    (h.forced (by simp) (by simp) (by intro z; cases z <;> simp))

/-- The coefficient through the unit in `a ⊗ (m ⊗ m)`. -/
def outerEntry (a : A) : kˣ :=
  Units.mk0 (F (g a) m m (g a) m (g 0))
    (h.forced (by simp) (by simp) (by intro z; cases z <;> simp))

/-- The coefficient of `m ⊗ a ⊗ m` at the tensor unit. -/
def innerEntry (a : A) : kˣ :=
  Units.mk0 (F m (g a) m (g 0) m m)
    (h.forced (by simp) (by simp) (by intro z; cases z <;> simp))

/-- Fix the bases of `a ⊗ b`, `m ⊗ a`, and the `a`-summand of `m ⊗ m`,
leaving the bases of `a ⊗ m` unchanged. -/
def normalizingGauge : Label A → Label A → Label A → kˣ
  | .grp a, .grp b, _ => (h.leftEntry a b)⁻¹
  | .duality, .grp a, _ => (h.innerEntry a)⁻¹
  | .duality, .duality, .grp a => ((h.leftEntry a 0) * h.outerEntry a)⁻¹
  | _, _, _ => 1

omit h in
/-- Three scalar normalizations of trivalent bases, before applying the pentagon. -/
def IsNormalGauge (G : FSymbol (Label A) k) : Prop :=
  (∀ a b, G (g a) (g b) m m (g (a + b)) m = 1) ∧
  (∀ a, G m (g a) m (g 0) m m = 1) ∧
  (∀ a, G (g a) m m (g a) m (g 0) = G (g 0) m m (g 0) m (g 0))

private theorem normal : IsNormalGauge (gaugeTransform h.normalizingGauge F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    change _ * (h.leftEntry a b : k) = _
    simp [normalizingGauge]
  · intro a
    change _ * (h.innerEntry a : k) = _
    simp [normalizingGauge, mul_assoc]
  · intro a
    change _ * (h.outerEntry a : k) = _ * (h.outerEntry 0 : k)
    simp only [normalizingGauge, one_mul]
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

variable (n : IsNormalGauge F)
include n

private theorem group (a b c : A) :
    F (g a) (g b) (g c) (g (a + b + c)) (g (a + b)) (g (b + c)) = 1 := by
  have e := h.single (g a) (g b) (g c) m m (g (a+b)) (g (a+b+c)) m m (g (b+c))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by intro z; cases z <;> simp [eq_comm]; tauto)
  have aux := n.1 a (b+c)
  rw [← add_assoc] at aux
  rw [aux, n.1, n.1, n.1, one_mul, mul_one, mul_one] at e
  exact e.symm

private theorem right (a b : A) :
    F m (g a) (g b) m m (g (a + b)) = 1 := by
  have e := h.single m (g a) (g b) m (g 0) m m m m (g (a+b))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by intro z; cases z <;> simp [eq_comm])
  simpa only [n.2.1, n.1, mul_one] using e.symm

private theorem outer_one (a b : A) : F (g a) m m (g (a + b)) m (g b) = 1 := by
  have e := h.single (g a) (g b) m m (g (a+b)) (g (a+b)) m (g 0) (g b) m
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by intro z; cases z <;> simp)
  have α := h.group n a b 0
  simp only [add_zero] at α
  rw [α, mul_one, n.1, one_mul, n.2.2 (a+b), n.2.2 b] at e
  exact mul_right_cancel₀ (h.outerEntry 0).ne_zero (e.symm.trans (one_mul _).symm)

private theorem inner_eq (a b : A) : F m (g a) m (g b) m m = (h.pairing b a : k) := by
  have e := h.single (g b) m (g a) m (g b) m m m (g 0) m
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by intro z; cases z <;> simp)
  have h₀ := h.outer_one n b 0
  rw [add_zero] at h₀
  rw [h₀, n.2.1, mul_one, mul_one, mul_one] at e
  exact e

private theorem pairing_symm (a b : A) : h.pairing a b = h.pairing b a := by
  have e := h.single m (g a) m (g b) (g b) m (g 0) m m m
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by intro z; cases z <;> simp)
  rw [h.inner_eq n a b, n.2.1, one_mul] at e
  have nz : F m m (g b) (g b) (g 0) m ≠ 0 :=
    h.forced (by simp) (by simp) (by intro z; cases z <;> simp)
  exact Units.ext (mul_left_cancel₀ nz e.symm)

private theorem pairing_zero (a : A) : h.pairing 0 a = 1 := by
  apply Units.ext
  rw [← h.inner_eq n, n.2.1, Units.val_one]

private theorem first_row (b : A) :
    F m m m m (g 0) (g b) = F m m m m (g 0) (g 0) := by
  have e := h.single m (g b) m m m m (g 0) (g 0) (g b) m
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by intro z; cases z <;> simp)
  have l := h.outer_one n b 0
  have r := h.right n b 0
  rw [add_zero] at l r
  simpa only [r, l, n.2.1, mul_one, one_mul] using e.symm

private theorem four (a b : A) :
    F m m m m (g a) (g b) = F m m m m (g 0) (g 0) * (↑(h.pairing a b)⁻¹ : k) := by
  have e := h.single (g a) m m m m m (g a) (g b) m (g 0)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by intro z; cases z <;> simp)
  have l := h.outer_one n a 0
  have r := n.1 a 0
  rw [add_zero] at l r
  rw [l, r, one_mul, one_mul, h.first_row n] at e
  rw [← e]
  change _ = _ * (h.pairing a b : k) * (↑(h.pairing a b)⁻¹ : k)
  simp

private theorem tau_ne_zero : F m m m m (g 0) (g 0) ≠ 0 := by
  obtain ⟨z, hz⟩ := h.row m m m m (g 0) (by simp) (by simp)
  cases z with
  | grp b => rwa [h.first_row n] at hz
  | duality => exact absurd (h.supported _ _ _ _ _ _ hz).2.2.1 (by simp)

private theorem last_one (a b : A) : F m m (g a) (g (b+a)) (g b) m = 1 := by
  have e := h.single m m (g a) m m (g b) (g (b+a)) m (g 0) m
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by intro z; cases z <;> simp)
  have col (x : A) : F m m m m (g x) (g 0) = F m m m m (g 0) (g 0) := by
    rw [h.four n, h.pairing_symm n x 0, h.pairing_zero n]
    simp
  rw [n.1, one_mul, n.2.1, mul_one, col b, col (b+a)] at e
  exact mul_right_cancel₀ (h.tau_ne_zero n) (e.symm.trans (one_mul _).symm)

private theorem normal_eq :
    F = fSymbol h.pairing (F m m m m (g 0) (g 0)) := by
  funext a b c d p q
  unfold fSymbol
  split
  next path =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases q <;> simp at path
    · rename_i a b c d p q
      obtain ⟨rfl, rfl, rfl, _⟩ := path
      exact h.group n a b c
    · subst_vars
      exact n.1 _ _
    · rfl
    · subst_vars
      exact h.outer_one n _ _
    · subst_vars
      exact h.right n _ _
    · rw [h.inner_eq n, h.pairing_symm n]
    · subst_vars
      exact h.last_one n _ _
    · exact h.four n _ _
  next path =>
    exact not_ne_iff.mp fun hn => path (h.supported _ _ _ _ _ _ hn)

omit n in
/-- The Tambara–Yamagami normal form. Every supported associator satisfying
the pentagon with no zero row admits a basis change to `fSymbol χ τ` with
`χ` symmetric and nondegenerate and `|A| * τ ^ 2 = 1`. -/
theorem normalForm :
    ∃ χ : A → A → kˣ, ∃ τ : k, IsParameterPair χ τ ∧
      gaugeTransform h.normalizingGauge F = fSymbol χ τ := by
  let G := gaugeTransform h.normalizingGauge F
  have hg : IsFusionSystem G := h.gauge h.normalizingGauge
  have hn : IsNormalGauge G := h.normal
  have eq := hg.normal_eq hn
  refine ⟨hg.pairing, G m m m m (g 0) (g 0), ?_, eq⟩
  apply (pentagon_iff _ _ (fun a => ⟨hg.pairing_zero hn a,
    (hg.pairing_symm hn a 0).trans (hg.pairing_zero hn a)⟩)).mp
  rw [← eq]
  exact hg.pentagon

end IsFusionSystem
end CatLib.TambaraYamagami
