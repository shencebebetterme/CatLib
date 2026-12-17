/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 00:32:43 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Cyclotomic

/-! # A Clifford representation for the six neighbours of ρ

The matrices are over the maximal real subfield of ℚ(ζ₁₆). We compute with
integer coordinates in the basis 1, x, y, z. There are two kinds of paths
of length two from ρ. Away from ρ there are pairs of paths and we need
their Clifford inner products. At ρ there are six paths and we check the
full matrix anticommutator.
-/

@[expose] public section
namespace CatLib.WZW.SymplecticFour.Spin

abbrev I := Fin 6
abbrev U := Fin 4

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

instance : Zero Quad := ⟨⟨0,0,0,0⟩⟩
instance : One Quad := ⟨⟨1,0,0,0⟩⟩
instance addQ : Add Quad := ⟨fun u v ↦ ⟨u.a+v.a, u.b+v.b, u.c+v.c, u.d+v.d⟩⟩
instance negQ : Neg Quad := ⟨fun u ↦ ⟨-u.a,-u.b,-u.c,-u.d⟩⟩
instance mulQ : Mul Quad := ⟨fun ⟨a,b,c,d⟩ ⟨e,f,g,k⟩ ↦
  ⟨a*e + 2*(b*f+c*g+d*k), a*f+b*e+b*g+c*f+c*k+d*g,
   a*g+c*e+b*f+b*k+d*f-d*k, a*k+d*e+b*g+c*f-c*k-d*g⟩⟩

/-- Matrices for the six summands of the tensor product with the vector. -/
def t : I → U → U → Quad :=
  ![![![⟨-1,2,-3,3⟩, ⟨0,0,0,0⟩, ⟨4,0,-7,8⟩, ⟨4,-4,2,0⟩],
    ![⟨0,0,0,0⟩, ⟨-1,2,-3,3⟩, ⟨-2,0,4,-4⟩, ⟨4,0,-7,8⟩],
    ![⟨7,-7,6,-3⟩, ⟨10,-8,6,-4⟩, ⟨1,-2,3,-3⟩, ⟨0,0,0,0⟩],
    ![⟨4,-4,3,-2⟩, ⟨7,-7,6,-3⟩, ⟨0,0,0,0⟩, ⟨1,-2,3,-3⟩]],
   ![![⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩],
    ![⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩],
    ![⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨0,0,0,0⟩],
    ![⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨-1,0,0,0⟩]],
   ![![⟨-1,0,1,-1⟩, ⟨0,0,0,0⟩, ⟨-4,2,3,-4⟩, ⟨0,0,0,0⟩],
    ![⟨0,0,0,0⟩, ⟨-1,0,1,-1⟩, ⟨0,0,0,0⟩, ⟨-4,2,3,-4⟩],
    ![⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨1,0,-1,1⟩, ⟨0,0,0,0⟩],
    ![⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨0,0,0,0⟩, ⟨1,0,-1,1⟩]],
   ![![⟨3,-2,1,-1⟩, ⟨0,0,0,0⟩, ⟨4,-3,1,-1⟩, ⟨-2,4,-4,0⟩],
    ![⟨0,0,0,0⟩, ⟨3,-2,1,-1⟩, ⟨-2,2,-1,0⟩, ⟨4,-3,1,-1⟩],
    ![⟨-7,7,-6,2⟩, ⟨-12,8,-5,6⟩, ⟨-3,2,-1,1⟩, ⟨0,0,0,0⟩],
    ![⟨-5,4,-3,2⟩, ⟨-7,7,-6,2⟩, ⟨0,0,0,0⟩, ⟨-3,2,-1,1⟩]],
   ![![⟨-3,2,0,-2⟩, ⟨0,0,0,0⟩, ⟨-8,4,4,-6⟩, ⟨0,0,2,-4⟩],
    ![⟨0,0,0,0⟩, ⟨-3,2,0,-2⟩, ⟨10,-4,-6,8⟩, ⟨-8,4,4,-6⟩],
    ![⟨4,-3,2,-1⟩, ⟨2,-4,4,0⟩, ⟨3,-2,0,2⟩, ⟨0,0,0,0⟩],
    ![⟨2,-2,1,0⟩, ⟨4,-3,2,-1⟩, ⟨0,0,0,0⟩, ⟨3,-2,0,2⟩]],
   ![![⟨-1,0,1,-1⟩, ⟨0,0,0,0⟩, ⟨-4,1,3,-3⟩, ⟨-2,0,2,0⟩],
    ![⟨0,0,0,0⟩, ⟨-1,0,1,-1⟩, ⟨4,-2,-3,4⟩, ⟨-4,1,3,-3⟩],
    ![⟨-1,0,0,1⟩, ⟨2,0,-1,-2⟩, ⟨1,0,-1,1⟩, ⟨0,0,0,0⟩],
    ![⟨1,0,0,0⟩, ⟨-1,0,0,1⟩, ⟨0,0,0,0⟩, ⟨1,0,-1,1⟩]]]

/-- Four times the normalized crossing matrix on the returning paths. -/
def c : I → I → Quad :=
  ![![⟨2,-1,2,-2⟩, ⟨0,-1,0,-1⟩, ⟨0,0,0,-1⟩, ⟨0,0,-1,1⟩, ⟨-4,3,-2,1⟩, ⟨0,1,1,0⟩],
   ![⟨0,0,-1,-1⟩, ⟨0,-1,2,-3⟩, ⟨0,-1,1,0⟩, ⟨2,-1,-2,2⟩, ⟨0,-1,0,-1⟩, ⟨0,0,0,-1⟩],
   ![⟨0,0,0,-1⟩, ⟨-4,3,-2,1⟩, ⟨-2,1,-2,2⟩, ⟨0,-1,-1,0⟩, ⟨0,1,0,1⟩, ⟨0,0,-1,1⟩],
   ![⟨0,-1,1,0⟩, ⟨-2,1,0,-1⟩, ⟨0,0,-1,-1⟩, ⟨2,1,-2,2⟩, ⟨-2,1,0,1⟩, ⟨0,0,0,-1⟩],
   ![⟨0,-1,1,0⟩, ⟨0,-1,0,-1⟩, ⟨0,0,1,1⟩, ⟨0,0,0,1⟩, ⟨0,1,-2,3⟩, ⟨2,-1,-2,2⟩],
   ![⟨0,0,1,1⟩, ⟨2,-1,0,-1⟩, ⟨0,-1,1,0⟩, ⟨0,0,0,-1⟩, ⟨-2,1,0,-1⟩, ⟨-2,-1,2,-2⟩]]

def w : I → Quad :=
  ![⟨0,0,1,1⟩, ⟨0,1,0,1⟩, ⟨0,0,1,1⟩, ⟨0,1,1,0⟩, ⟨0,1,0,1⟩, ⟨0,1,1,0⟩]

def h : I → ℕ := ![5, 2, 1, 15, 14, 3]

def edge (i j : I) : Bool :=
  (![ ![true, false, true, true, true, false],
    ![false, true, true, true, false, true],
    ![true, true, true, false, false, true],
    ![true, true, false, true, true, true],
    ![true, false, false, true, true, true],
    ![false, true, true, true, true, true]] : I → I → Bool) i j

def ratio : I → I → Quad :=
  ![![⟨2,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨-2,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,0⟩],
   ![⟨0,0,-1,0⟩, ⟨2,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,-1,0⟩, ⟨-2,0,0,0⟩, ⟨0,0,1,0⟩],
   ![⟨-2,0,0,0⟩, ⟨0,0,1,0⟩, ⟨2,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,0⟩],
   ![⟨0,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,0⟩, ⟨2,0,0,0⟩, ⟨0,0,1,0⟩, ⟨-2,0,0,0⟩],
   ![⟨0,0,1,0⟩, ⟨-2,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,1,0⟩, ⟨2,0,0,0⟩, ⟨0,0,-1,0⟩],
   ![⟨0,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,0⟩, ⟨-2,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨2,0,0,0⟩]]

def prod (i j : I) (u v : U) : Quad :=
  t i u 0 * t j 0 v + t i u 1 * t j 1 v + t i u 2 * t j 2 v + t i u 3 * t j 3 v

def term (i j : I) (u v : U) (k : I) :=
  c i k * c k j * (prod i k u v + prod k j u v)

set_option maxHeartbeats 4000000 in
private theorem returning : ∀ (i j : I) (u v : U),
    let f := term i j u v
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 = 0 := by decide +kernel

private theorem square : ∀ (i : I) (u v : U), prod i i u v = if u = v then 1 else 0 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem pairs : ∀ (i j : I), edge i j → ∀ (u v : U),
    ((⟨0,1,0,0⟩ : Quad) + -ratio i j) * (prod i j u v + prod j i u v) =
      (⟨-4,2,0,0⟩ : Quad) * (if u = v then 1 else 0) := by decide +kernel

noncomputable section

def eval (u : Quad) : ℂ := u.a + u.b * (x : ℂ) + u.c * (y : ℂ) + u.d * (z : ℂ)

@[simp] theorem eval_zero : eval 0 = 0 := by
  change eval ⟨0,0,0,0⟩ = _
  simp [eval]

@[simp] theorem eval_one : eval 1 = 1 := by
  change eval ⟨1,0,0,0⟩ = _
  simp [eval]

@[simp] theorem eval_add (u v : Quad) : eval (u + v) = eval u + eval v := by
  change eval (⟨u.a+v.a, u.b+v.b, u.c+v.c, u.d+v.d⟩) = _
  simp [eval]
  ring

@[simp] theorem eval_neg (u : Quad) : eval (-u) = -eval u := by
  change eval (⟨-u.a,-u.b,-u.c,-u.d⟩) = _
  simp [eval]
  ring

@[simp] theorem eval_mul (u v : Quad) : eval (u * v) = eval u * eval v := by
  obtain ⟨a,b,c,d⟩ := u
  obtain ⟨e,f,g,k⟩ := v
  apply Complex.ext
  · change (eval (⟨a*e + 2*(b*f+c*g+d*k), a*f+b*e+b*g+c*f+c*k+d*g,
        a*g+c*e+b*f+b*k+d*f-d*k, a*k+d*e+b*g+c*f-c*k-d*g⟩)).re = _
    simp [eval]
    linear_combination -(b*f : ℝ)*x_sq - (b*g+c*f : ℝ)*xy - (b*k+d*f : ℝ)*xz -
      (c*g : ℝ)*y_sq - (c*k+d*g : ℝ)*yz - (d*k : ℝ)*z_sq
  · simp [eval]

abbrev Mat := Matrix U U ℂ

def spin (i : I) : Mat := Matrix.of fun u v ↦ eval (t i u v)

def cross (i j : I) := eval (c i j) / 4

def weight (i : I) := eval (w i) / 4

theorem eval_prod (i j : I) (u v : U) : eval (prod i j u v) = (spin i * spin j) u v := by
  simp [prod, spin, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem spin_sq (i : I) : spin i * spin i = 1 := by
  ext u v
  rw [← eval_prod, square, Matrix.one_apply]
  split <;> simp

theorem spin_pairs (i j : I) (e : edge i j) :
    ((x : ℂ) - eval (ratio i j)) • (spin i * spin j + spin j * spin i) =
      (2 * ((x : ℂ) - 2)) • (1 : Mat) := by
  ext u v
  have p := congrArg eval (pairs i j e u v)
  simp only [eval_mul, eval_add, eval_neg, eval_prod] at p
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, smul_eq_mul, sub_eq_add_neg]
  simp only [show eval ⟨0,1,0,0⟩ = x by simp [eval],
    show eval ⟨-4,2,0,0⟩ = 2 * ((x : ℂ) - 2) by simp [eval]; ring] at p
  rw [p]; split <;> simp

theorem spin_cross (i j : I) :
    ∑ k, (cross i k * cross k j) • (spin i * spin k + spin k * spin j) = 0 := by
  ext u v
  have p := congrArg eval (returning i j u v)
  simp only [term, eval_add, eval_mul, eval_prod, eval_zero] at p
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Matrix.zero_apply, cross, Fin.sum_univ_succ]
  norm_num [Fin.succ]
  linear_combination p / 16

end

end CatLib.WZW.SymplecticFour.Spin
