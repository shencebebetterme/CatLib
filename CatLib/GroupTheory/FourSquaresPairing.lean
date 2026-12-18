/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:54:00 +08:00
-/
module

public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Algebra.Group.Prod
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Abel

/-! # A natural anti-isometry on the fourth power of a finite abelian group -/

@[expose] public section
noncomputable section
namespace CatLib.FourSquaresPairing
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {A K : Type*} [CommGroup A] [CommGroup K]

/-- Orthogonal direct sum of a pairing with itself. -/
def double (b : A →* A →* K) : A × A →* A × A →* K where
  toFun x := ((b x.1).comp (MonoidHom.fst _ _)) * ((b x.2).comp (MonoidHom.snd _ _))
  map_one' := by ext; simp
  map_mul' x y := by ext; simp; ac_rfl

@[simp] theorem double_apply (b : A →* A →* K) (x y : A × A) :
    double b x y = b x.1 y.1 * b x.2 y.2 := rfl

/-- The two by two block with rows (f,g) and (-g*,f*). -/
def block (f g s t : A →* A) : A × A →* A × A where
  toFun x := (f x.1 * g x.2,(t x.1)⁻¹ * s x.2)
  map_one' := by simp
  map_mul' x y := by ext <;> simp <;> ac_rfl

theorem cancel_middle (a b c d e f : K) :
    a*b*(c*d)*(e*b⁻¹*(c⁻¹*f)) = a*f*(e*d) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_inv]
  abel

theorem block_norm (b : A →* A →* K) (f g s t : A →* A) (m n : ℕ)
    (nf : ∀ x y, b (f x) (f y) = b x y ^ m) (ns : ∀ x y, b (s x) (s y) = b x y ^ m)
    (ng : ∀ x y, b (g x) (g y) = b x y ^ n) (nt : ∀ x y, b (t x) (t y) = b x y ^ n)
    (fg : ∀ x y, b (f x) (g y) = b (t x) (s y))
    (gf : ∀ x y, b (g x) (f y) = b (s x) (t y)) (x y : A × A) :
    double b (block f g s t x) (block f g s t y) = double b x y ^ (m+n) := by
  simp only [double_apply,block,MonoidHom.coe_mk,OneHom.coe_mk,map_mul,map_inv,
    MonoidHom.mul_apply,MonoidHom.inv_apply,mul_inv,inv_inv]
  rw [fg,gf,cancel_middle,nf,ns,nt,ng,pow_add,mul_pow,mul_pow]

def scale (n : ℕ) : A →* A := (MonoidHom.id A) ^ n

theorem scale_norm (b : A →* A →* K) (n : ℕ) (x y : A) :
    b (scale n x) (scale n y) = b x y ^ (n ^ 2) := by
  change b (x ^ n) (y ^ n) = _
  rw [map_pow,map_pow,MonoidHom.pow_apply,← pow_mul,sq]

def plane (a b : ℕ) : A × A →* A × A := block (scale a) (scale b) (scale a) (scale b)

def transpose (a b : ℕ) : A × A →* A × A :=
  block (scale a) (scale b)⁻¹ (scale a) (scale b)⁻¹

theorem plane_norm (r : A →* A →* K) (a b : ℕ) (x y : A × A) :
    double r (plane a b x) (plane a b y) = double r x y ^ (a ^ 2 + b ^ 2) := by
  apply block_norm r _ _ _ _ _ _ (scale_norm r a) (scale_norm r a)
    (scale_norm r b) (scale_norm r b)
  all_goals
    intro i j
    simp only [scale,MonoidHom.pow_apply,MonoidHom.id_apply,map_pow]
    rw [← pow_mul,← pow_mul,Nat.mul_comm]

theorem transpose_norm (r : A →* A →* K) (a b : ℕ) (x y : A × A) :
    double r (transpose a b x) (transpose a b y) = double r x y ^ (a ^ 2 + b ^ 2) := by
  have neg (i j : A) : r ((scale b)⁻¹ i) ((scale b)⁻¹ j) = r i j ^ (b ^ 2) := by
    simp only [MonoidHom.inv_apply,map_inv,inv_inv,scale_norm]
  apply block_norm r _ _ _ _ _ _ (scale_norm r a) (scale_norm r a) neg neg
  all_goals
    intro i j
    simp only [scale,MonoidHom.inv_apply,MonoidHom.pow_apply,MonoidHom.id_apply,map_pow,map_inv,inv_pow]
    rw [← pow_mul,← pow_mul,Nat.mul_comm]

theorem move_plane (r : A →* A →* K) (a b : ℕ) (x y : A × A) :
    double r (plane a b x) y = double r x (transpose a b y) := by
  simp only [double_apply,plane,transpose,block,scale,MonoidHom.coe_mk,OneHom.coe_mk,
    MonoidHom.inv_apply,MonoidHom.pow_apply,MonoidHom.id_apply,map_mul,map_inv,map_pow,
    MonoidHom.mul_apply,inv_inv]
  ac_rfl

theorem move_transpose (r : A →* A →* K) (a b : ℕ) (x y : A × A) :
    double r (transpose a b x) y = double r x (plane a b y) := by
  simp only [double_apply,plane,transpose,block,scale,MonoidHom.coe_mk,OneHom.coe_mk,
    MonoidHom.inv_apply,MonoidHom.pow_apply,MonoidHom.id_apply,map_mul,map_inv,map_pow,
    MonoidHom.mul_apply,inv_inv]
  ac_rfl

theorem commute_plane (a b c d : ℕ) (x : A × A) :
    transpose a b (plane c d x) = plane c d (transpose a b x) := by
  ext <;> simp only [plane,transpose,block,scale,MonoidHom.coe_mk,OneHom.coe_mk,
    MonoidHom.inv_apply,MonoidHom.pow_apply,MonoidHom.id_apply,mul_pow,inv_pow,
    ← pow_mul,inv_inv,mul_inv]
  all_goals
    simp only [Nat.mul_comm]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_inv]
    abel

abbrev Four (A : Type*) := (A × A) × (A × A)

/-- Left multiplication by a quaternion of norm a² + b² + c² + d². -/
def quaternion (a b c d : ℕ) : Four A →* Four A :=
  block (plane a b) (plane c d) (transpose a b) (transpose c d)

theorem quaternion_norm (r : A →* A →* K) (a b c d : ℕ) (x y : Four A) :
    double (double r) (quaternion a b c d x) (quaternion a b c d y) =
      double (double r) x y ^ (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  rw [add_assoc (a ^ 2 + b ^ 2)]
  apply block_norm _ _ _ _ _ _ _ (plane_norm r a b) (transpose_norm r a b)
    (plane_norm r c d) (transpose_norm r c d)
  · intro i j
    rw [move_plane,move_transpose,commute_plane]
  · intro i j
    rw [move_plane,move_transpose,commute_plane]

/-- The endomorphism on a double induced by two copies of the same map. -/
def twice (e : A →* A) : A × A →* A × A := e.prodMap e

theorem quaternion_natural (e : A →* A) (a b c d : ℕ) (x : Four A) :
    twice (twice e) (quaternion a b c d x) = quaternion a b c d (twice (twice e) x) := by
  ext <;> simp [quaternion,plane,transpose,block,twice,scale]

/-- Any finite abelian group with a bicharacter has a canonical family of
isotropic graphs in its eighth power. The graph commutes with *all*
diagonal endomorphisms, independently of the choice of pairing. -/
theorem natural_graph [Finite A] (K : Type*) [CommGroup K] :
    ∃ t : Four A →* Four A,
      (∀ e : A →* A, ∀ x, twice (twice e) (t x) = t (twice (twice e) x)) ∧
      ∀ (r : A →* A →* K) (x y : Four A),
        double (double (double r)) (x,t x) (y,t y) = 1 := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares (Nat.card (Four A) - 1)
  refine ⟨quaternion a b c d,fun e => quaternion_natural e a b c d,?_⟩
  intro r x y
  change double (double r) x y * double (double r) (quaternion a b c d x) (quaternion a b c d y) = 1
  rw [quaternion_norm,h,mul_comm,← pow_succ,Nat.sub_add_cancel (Nat.card_pos (α := Four A)),
    ← map_pow,pow_card_eq_one',map_one]

end CatLib.FourSquaresPairing
