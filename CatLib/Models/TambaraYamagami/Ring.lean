/-
Adapted from PaperLib.CategoryTheory.Monoidal.TambaraYamagami (e40841e3).
Released under Apache 2.0. See licenses/PaperLib-LICENSE.
-/
module

public import CatLib.Models.TambaraYamagami.Fusion
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The integral Tambara–Yamagami ring and its dimension character -/

@[expose] public section

namespace CatLib.TambaraYamagami

/-- The Grothendieck fusion ring of a Tambara–Yamagami category over `A`, realized on formal
`ℤ`-linear combinations `Label A → ℤ`. -/
@[ext]
structure FusionRing (A : Type*) where
  /-- Coefficient of each simple object in the formal `ℤ`-linear combination. -/
  coeff : Label A → ℤ

namespace FusionRing

section RingStructure

variable {A : Type*}

/-- Zero element of `FusionRing A`. -/
instance instZero : Zero (FusionRing A) := ⟨⟨0⟩⟩

/-- Pointwise addition on `FusionRing A`. -/
instance instAdd : Add (FusionRing A) := ⟨fun x y ↦ ⟨x.coeff + y.coeff⟩⟩

/-- Pointwise negation on `FusionRing A`. -/
instance instNeg : Neg (FusionRing A) := ⟨fun x ↦ ⟨-x.coeff⟩⟩

/-- Pointwise subtraction on `FusionRing A`. -/
instance instSub : Sub (FusionRing A) := ⟨fun x y ↦ ⟨x.coeff - y.coeff⟩⟩

/-- Natural-number scalar multiplication on `FusionRing A`. -/
instance instSMulNat : SMul ℕ (FusionRing A) := ⟨fun n x ↦ ⟨n • x.coeff⟩⟩

/-- Integer scalar multiplication on `FusionRing A`. -/
instance instSMulInt : SMul ℤ (FusionRing A) := ⟨fun n x ↦ ⟨n • x.coeff⟩⟩

@[simp, grind =] theorem zero_coeff (u : Label A) :
    (0 : FusionRing A).coeff u = 0 := rfl

@[simp, grind =] theorem add_coeff (x y : FusionRing A) (u : Label A) :
    (x + y).coeff u = x.coeff u + y.coeff u := rfl

@[simp, grind =] theorem neg_coeff (x : FusionRing A) (u : Label A) :
    (-x).coeff u = -x.coeff u := rfl

@[simp, grind =] theorem sub_coeff (x y : FusionRing A) (u : Label A) :
    (x - y).coeff u = x.coeff u - y.coeff u := rfl

@[simp, grind =] theorem nsmul_coeff (n : ℕ) (x : FusionRing A)
    (u : Label A) : (n • x).coeff u = n • x.coeff u := rfl

@[simp, grind =] theorem zsmul_coeff (n : ℤ) (x : FusionRing A)
    (u : Label A) : (n • x).coeff u = n • x.coeff u := rfl

/-- Underlying additive commutative group structure on `FusionRing A`. -/
instance instAddCommGroup : AddCommGroup (FusionRing A) where
  add_assoc _ _ _ := FusionRing.ext <| funext fun _ ↦ add_assoc _ _ _
  zero_add _ := FusionRing.ext <| funext fun _ ↦ zero_add _
  add_zero _ := FusionRing.ext <| funext fun _ ↦ add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := FusionRing.ext <| funext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := FusionRing.ext <| funext fun _ ↦ succ_nsmul _ _
  neg_add_cancel _ := FusionRing.ext <| funext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := FusionRing.ext <| funext fun _ ↦ sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' _ := FusionRing.ext <| funext fun _ ↦ zero_zsmul _
  zsmul_succ' _ _ := FusionRing.ext <| funext fun _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := FusionRing.ext <| funext fun _ ↦ SubNegMonoid.zsmul_neg' _ _
  add_comm _ _ := FusionRing.ext <| funext fun _ ↦ add_comm _ _

@[simp] theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → FusionRing A)
    (u : Label A) :
    (∑ i ∈ s, f i).coeff u = ∑ i ∈ s, (f i).coeff u :=
  map_sum (AddMonoidHom.mk' (fun x : FusionRing A ↦ x.coeff u) fun _ _ ↦ rfl) f s

/-- Basis element `[grp a]` in `FusionRing A`. -/
noncomputable def ofGrp (a : A) : FusionRing A := ⟨Finsupp.single (.grp a) 1⟩

/-- Basis element `[duality]` in `FusionRing A`. -/
noncomputable def dualityElem : FusionRing A := ⟨Finsupp.single .duality 1⟩

@[simp, grind =] theorem ofGrp_coeff_grp [DecidableEq A] (a b : A) :
    (ofGrp a).coeff (.grp b) = if a = b then 1 else 0 := by simp [ofGrp, Finsupp.single_apply]

@[simp, grind =] theorem ofGrp_coeff_duality (a : A) :
    (ofGrp a).coeff .duality = 0 := by simp [ofGrp]

@[simp, grind =] theorem dualityElem_coeff_grp (a : A) :
    (dualityElem : FusionRing A).coeff (.grp a) = 0 := by simp [dualityElem]

@[simp, grind =] theorem dualityElem_coeff_duality :
    (dualityElem : FusionRing A).coeff .duality = 1 := by simp [dualityElem]

/-- Multiplicative identity `1 = [grp 0]` of `FusionRing A`. -/
noncomputable instance instOne [Zero A] : One (FusionRing A) := ⟨ofGrp 0⟩

/-- The identity grade `0 : A` maps to `1` in `FusionRing A`. -/
@[simp, grind =] theorem ofGrp_zero [Zero A] : ofGrp (0 : A) = 1 := rfl

@[simp] theorem one_coeff_grp [Zero A] [DecidableEq A] (a : A) :
    (1 : FusionRing A).coeff (.grp a) = if 0 = a then 1 else 0 := ofGrp_coeff_grp 0 a

@[simp] theorem one_coeff_duality [Zero A] :
    (1 : FusionRing A).coeff .duality = 0 := ofGrp_coeff_duality 0

/-- Fusion product on `FusionRing A`. -/
instance instMul [AddCommGroup A] [Fintype A] : Mul (FusionRing A) where
  mul x y :=
    ⟨fun
      | .grp c => (∑ a : A, x.coeff (.grp a) * y.coeff (.grp (c - a))) +
          x.coeff .duality * y.coeff .duality
      | .duality => (∑ a : A, x.coeff (.grp a)) * y.coeff .duality +
          x.coeff .duality * (∑ a : A, y.coeff (.grp a))⟩

@[simp, grind =] theorem mul_coeff_grp [AddCommGroup A] [Fintype A]
    (x y : FusionRing A) (c : A) :
    (x * y).coeff (.grp c) = (∑ a : A, x.coeff (.grp a) * y.coeff (.grp (c - a))) +
      x.coeff .duality * y.coeff .duality := rfl

@[simp, grind =] theorem mul_coeff_duality [AddCommGroup A] [Fintype A]
    (x y : FusionRing A) :
    (x * y).coeff .duality = (∑ a : A, x.coeff (.grp a)) * y.coeff .duality +
      x.coeff .duality * (∑ a : A, y.coeff (.grp a)) := rfl

/-- Convolution expansion of `(x * y).coeff z` against `fusion`. -/
theorem mul_coeff_eq_sum_fusion [AddCommGroup A] [Fintype A] [DecidableEq A]
    (x y : FusionRing A) (z : Label A) :
    (x * y).coeff z = ∑ u : Label A, ∑ v : Label A,
      (fusion u v z : ℤ) * x.coeff u * y.coeff v := by
  cases z with
  | grp c =>
    simp only [mul_coeff_grp, sum_label, fusion_grp_grp_grp,
      fusion_grp_duality_grp, fusion_duality_grp_grp,
      fusion_duality_duality_grp, Nat.cast_zero, zero_mul, add_zero, zero_add,
      Finset.sum_const_zero, Nat.cast_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (c - a)]
    · simp
    · intro b _ hb
      have hne : a + b ≠ c := fun h ↦ hb (eq_sub_of_add_eq' h)
      simp [hne]
    · simp
  | duality => simp [sum_label, Finset.sum_mul, Finset.mul_sum, add_comm]

private lemma sum_grp_conv_comm [AddCommGroup A] [Fintype A] (f g : A → ℤ) (c : A) :
    ∑ a : A, f a * g (c - a) = ∑ b : A, g b * f (c - b) := by
  rw [← Equiv.sum_comp (Equiv.subLeft c)]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [mul_comm]

private lemma sum_grp_conv_assoc [AddCommGroup A] [Fintype A] (f g h : A → ℤ) (d : A) :
    ∑ b : A, (∑ a : A, f a * g (b - a)) * h (d - b) =
      ∑ a : A, f a * ∑ c : A, g c * h (d - a - c) := by
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight a)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hd : d - (c + a) = d - a - c := by abel
  simp [hd, mul_assoc]

private lemma sum_grp_conv_total {R : Type*} [AddCommGroup A] [Fintype A] [CommRing R]
    (f g : A → R) :
    ∑ b : A, ∑ a : A, f a * g (b - a) = (∑ a : A, f a) * (∑ b : A, g b) := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight a)]
  simp

/-- Commutative Grothendieck ring structure on `FusionRing A`. -/
noncomputable instance instCommRing [AddCommGroup A] [Fintype A] :
    CommRing (FusionRing A) where
  left_distrib x y z := by ext u; cases u <;> simp [mul_add, Finset.sum_add_distrib] <;> ring
  right_distrib x y z := by ext u; cases u <;> simp [add_mul, Finset.sum_add_distrib] <;> ring
  zero_mul x := by ext u; cases u <;> simp
  mul_zero x := by ext u; cases u <;> simp
  mul_assoc x y z := by
    ext u; cases u with
    | grp d =>
      simp only [mul_coeff_grp, mul_coeff_duality, add_mul, mul_add, Finset.sum_add_distrib]
      rw [sum_grp_conv_assoc (fun a ↦ x.coeff (.grp a)) (fun b ↦ y.coeff (.grp b))
        (fun c ↦ z.coeff (.grp c)) d]
      have h1 : ∑ a : A, x.coeff .duality * y.coeff .duality * z.coeff (.grp (d - a)) =
          x.coeff .duality * y.coeff .duality * ∑ a : A, z.coeff (.grp a) := by
        rw [← Finset.mul_sum, ← Equiv.sum_comp (Equiv.subLeft d)]; simp
      have h2 : ∑ a : A, x.coeff (.grp a) * (y.coeff .duality * z.coeff .duality) =
          (∑ a : A, x.coeff (.grp a)) * y.coeff .duality * z.coeff .duality := by
        rw [← Finset.sum_mul, mul_assoc]
      rw [h1, h2]; ring
    | duality =>
      simp only [mul_coeff_duality, mul_coeff_grp, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [sum_grp_conv_total (fun a ↦ x.coeff (.grp a)) (fun b ↦ y.coeff (.grp b)),
        sum_grp_conv_total (fun b ↦ y.coeff (.grp b)) (fun c ↦ z.coeff (.grp c))]
      ring
  one_mul x := by
    classical
    ext u; cases u <;> simp
  mul_comm x y := by
    ext u; cases u with
    | grp c =>
      simp only [mul_coeff_grp]
      rw [sum_grp_conv_comm (fun a ↦ x.coeff (.grp a)) (fun b ↦ y.coeff (.grp b)) c,
        mul_comm (x.coeff .duality)]
    | duality => simp only [mul_coeff_duality]; ring
  mul_one x := by
    classical
    ext u; cases u with
    | grp c =>
      simp only [mul_coeff_grp, one_coeff_grp, one_coeff_duality, mul_zero, add_zero]
      rw [Finset.sum_eq_single c]
      · simp
      · intro a _ ha
        have hne : (0 : A) ≠ c - a := fun h ↦ ha (sub_eq_zero.mp h.symm).symm
        simp [hne]
      · simp
    | duality => simp

/-- Group-like multiplication law `[grp a] * [grp b] = [grp (a + b)]` in `FusionRing A`. -/
@[simp, grind =] theorem ofGrp_mul_ofGrp [AddCommGroup A] [Fintype A] (a b : A) :
    ofGrp a * ofGrp b = ofGrp (a + b) := by
  classical
  ext u; cases u with
  | grp c =>
    simp only [mul_coeff_grp, ofGrp_coeff_grp, ofGrp_coeff_duality, mul_zero, add_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases h : a + b = c
    · subst h; simp
    · have hne : b ≠ c - a := fun hb ↦ h (by rw [hb]; abel)
      simp [h, hne]
  | duality => simp

/-- Left absorption `[grp a] * [duality] = [duality]` in `FusionRing A`. -/
@[simp, grind =] theorem ofGrp_mul_dualityElem [AddCommGroup A] [Fintype A] (a : A) :
    ofGrp a * dualityElem = dualityElem := by
  classical
  ext u; cases u <;> simp

/-- Right absorption `[duality] * [grp a] = [duality]` in `FusionRing A`. -/
@[simp, grind =] theorem dualityElem_mul_ofGrp [AddCommGroup A] [Fintype A] (a : A) :
    dualityElem * ofGrp a = dualityElem := by
  rw [mul_comm, ofGrp_mul_dualityElem]

/-- Self-duality fusion law `[duality] ^ 2 = ∑ a : A, [grp a]` in `FusionRing A`. -/
@[simp, grind =] theorem dualityElem_sq [AddCommGroup A] [Fintype A] :
    (dualityElem : FusionRing A) ^ 2 = ∑ a : A, ofGrp a := by
  classical
  rw [sq]; ext u; cases u <;> simp

/-- Basis expansion of any element `x : FusionRing A`. -/
theorem eq_sum_ofGrp_add_dualityElem [AddCommGroup A] [Fintype A] (x : FusionRing A) :
    x = (∑ a : A, x.coeff (.grp a) • ofGrp a) + x.coeff .duality • dualityElem := by
  classical
  ext u; cases u with
  | grp c =>
    simp only [add_coeff, sum_coeff, zsmul_coeff, ofGrp_coeff_grp, dualityElem_coeff_grp,
      smul_eq_mul, mul_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  | duality =>
    simp only [add_coeff, sum_coeff, zsmul_coeff, ofGrp_coeff_duality, dualityElem_coeff_duality,
      smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add, mul_one]

end RingStructure

end FusionRing

section QuantumDimension

/-- Value of the positive dimension character on each label: `1` on invertible grades and
`√|A|` on `duality`. -/
noncomputable def dimension (A : Type*) [Fintype A] : Label A → ℝ
  | .grp _ => 1
  | .duality => Real.sqrt (Fintype.card A)

@[simp, grind =] theorem dimension_grp {A : Type*} [Fintype A] (a : A) :
    dimension A (.grp a) = 1 := rfl

@[simp, grind =] theorem dimension_duality (A : Type*) [Fintype A] :
    dimension A .duality = Real.sqrt (Fintype.card A) := rfl

/-- The sum of squared label dimensions equals `2 * |A|`. -/
theorem sum_sq_dimension (A : Type*) [Fintype A] :
    ∑ x : Label A, (dimension A x) ^ 2 = 2 * (Fintype.card A : ℝ) := by
  rw [sum_label]
  simp only [dimension_grp, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, dimension_duality, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- Positive dimension character `FusionRing A →+* ℝ` sending `[grp a] ↦ 1` and
`[duality] ↦ √|A|`. -/
noncomputable def dimensionHom (A : Type*) [AddCommGroup A] [Fintype A] :
    FusionRing A →+* ℝ where
  toFun x := ∑ u : Label A, (x.coeff u : ℝ) * dimension A u
  map_one' := by classical simp [sum_label]
  map_mul' x y := by
    rw [sum_label, sum_label, sum_label]
    simp only [FusionRing.mul_coeff_grp, FusionRing.mul_coeff_duality,
      dimension_grp, dimension_duality, mul_one, Int.cast_add, Int.cast_mul,
      Int.cast_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hconv :
        ∑ c : A, ∑ a : A, (x.coeff (.grp a) : ℝ) * (y.coeff (.grp (c - a)) : ℝ) =
          (∑ a : A, (x.coeff (.grp a) : ℝ)) * (∑ b : A, (y.coeff (.grp b) : ℝ)) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight a)]; simp
    have hsq : (Fintype.card A : ℝ) * ((x.coeff .duality : ℝ) * (y.coeff .duality : ℝ)) =
        (Real.sqrt (Fintype.card A) * Real.sqrt (Fintype.card A)) *
          ((x.coeff .duality : ℝ) * (y.coeff .duality : ℝ)) := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [hconv, hsq]
    ring
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem dimensionHom_apply {A : Type*} [AddCommGroup A] [Fintype A]
    (x : FusionRing A) :
    dimensionHom A x =
      ∑ u : Label A, (x.coeff u : ℝ) * dimension A u := rfl

@[simp, grind =] theorem dimensionHom_ofGrp {A : Type*} [AddCommGroup A] [Fintype A]
    (a : A) : dimensionHom A (.ofGrp a) = 1 := by
  classical simp [dimensionHom_apply, sum_label]

@[simp, grind =] theorem dimensionHom_dualityElem (A : Type*) [AddCommGroup A]
    [Fintype A] : dimensionHom A .dualityElem = Real.sqrt (Fintype.card A) := by
  simp [dimensionHom_apply, sum_label]

end QuantumDimension

end CatLib.TambaraYamagami
