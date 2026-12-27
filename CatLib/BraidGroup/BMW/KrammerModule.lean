/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/BMW/KrammerModule, Lemmas/BMW/KrammerUniversal.
-/
module

public import CatLib.BraidGroup.BMW.Basic
public import CatLib.BraidGroup.LawrenceKrammer.Cap
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Module
public import CatLib.BraidGroup.LawrenceKrammer.Vector

@[expose] public section

/-!
# The Lawrence–Krammer module as a module over the Birman–Murakami–Wenzl algebra

Let `κ`, `t` be units of a commutative ring `R` and put `q = -κ⁻²`, `l = -κ³ / t` and
`m = κ + κ⁻¹`, assumed to be a unit. Zinno's comparison of the Lawrence–Krammer representation
with the Birman–Murakami–Wenzl algebra starts from the observation that the rescaled
Lawrence–Krammer matrices `κ σ_i` satisfy the relations of the crossing generators of the
algebra with parameters `l` and `m`. This file proves it.

## Main definitions

* `CatLib.BMWAlgebra.KrammerParams κ t q l m`: the relations between the parameters.
* `CatLib.BMWAlgebra.krammerGen`, `CatLib.BMWAlgebra.krammerCap`: the matrices `κ σ_i` and the multiples of
  the cup–cap matrices `LawrenceKrammer.capMatrix` that satisfy the defining relations.
* `CatLib.BMWAlgebra.krammerAction`: the algebra map from `CatLib.BMWAlgebra R l m n` to the endomorphisms of
  the free module on the pairs `(j, k)`, `j < k < n`, which sends the generator `g i` to `κ`
  times the matrix `LawrenceKrammer.genMatrix q t n i`, and the generator `e i` to an operator
  of rank one with image spanned by the basis vector `v_{i,i+1}`.
-/

namespace CatLib.BMWAlgebra

open LawrenceKrammer

open scoped Matrix

variable {R : Type*} [CommRing R]

/-- The relations between the parameters `q`, `t` of the Lawrence–Krammer representation and
the parameters `l`, `m` of the Birman–Murakami–Wenzl algebra in Zinno's theorem: `q = -κ⁻²`,
`l = -κ³ / t` and `m = κ + κ⁻¹`, written without inverses. -/
structure KrammerParams (κ t q l m : Rˣ) : Prop where
  /-- `q = -κ⁻²`. -/
  q_mul : (q : R) * (κ : R) ^ 2 = -1
  /-- `l = -κ³ / t`. -/
  l_mul : (l : R) * (t : R) = -(κ : R) ^ 3
  /-- `m = κ + κ⁻¹`. -/
  m_mul : (m : R) * (κ : R) = (κ : R) ^ 2 + 1

/-- The loop value `δ = (l + l⁻¹) / m - 1` in terms of `κ` and `t`:
`δ = -(t + κ⁴)(t + κ²) / (κ² t (κ² + 1))`. -/
theorem KrammerParams.delta_mul {κ t q l m : Rˣ} (h : KrammerParams κ t q l m) :
    delta l m * ((κ : R) ^ 2 * t * ((κ : R) ^ 2 + 1)) =
      -(((t : R) + (κ : R) ^ 4) * ((t : R) + (κ : R) ^ 2)) := by
  have hl := h.l_mul
  have hm := h.m_mul
  have hl' : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
  have hm' : (m : R) * ((m⁻¹ : Rˣ) : R) = 1 := Units.mul_inv m
  rw [delta]
  grind

/-- The scalar `(q t (q - 1))⁻¹ = (q² t m κ)⁻¹` by which the cup–cap matrix is multiplied to
give the action of the generator `e i`. -/
def capScalar (κ t q m : Rˣ) : R :=
  ((q ^ 2 * t * m * κ)⁻¹ : Rˣ)

/-- The defining property of `capScalar`. -/
theorem capScalar_mul (κ t q m : Rˣ) :
    capScalar κ t q m * ((q : R) ^ 2 * t * m * κ) = 1 := by
  have h : (((q ^ 2 * t * m * κ)⁻¹ * (q ^ 2 * t * m * κ) : Rˣ) : R) = 1 := by
    rw [inv_mul_cancel, Units.val_one]
  simpa only [capScalar, Units.val_mul, Units.val_pow_eq_pow_val] using h

/-- The rescaled Lawrence–Krammer matrix `κ σ_i`, which gives the action of the generator
`g i`. -/
def krammerGen (κ t q : Rˣ) (n : ℕ) (i : Fin (n - 1)) : Matrix (Pair n) (Pair n) R :=
  (κ : R) • genMatrix (q : R) (t : R) n i

/-- The multiple of the cup–cap matrix that gives the action of the generator `e i`. -/
def krammerCap (κ t q m : Rˣ) (n : ℕ) (i : Fin (n - 1)) : Matrix (Pair n) (Pair n) R :=
  capScalar κ t q m • capMatrix (q : R) (t : R) n i

variable {κ t q l m : Rˣ}

/-- The matrix `κ σ_i` times `m (1 + e_i) - κ σ_i` is the identity. -/
theorem krammerGen_mul_inv (h : KrammerParams κ t q l m) (n : ℕ) (i : Fin (n - 1)) :
    krammerGen κ t q n i * ((m : R) • (1 + krammerCap κ t q m n i) - krammerGen κ t q n i) = 1 := by
  have hq := h.q_mul
  have hm := h.m_mul
  have hc := capScalar_mul κ t q m
  simp only [krammerGen, krammerCap, mul_sub, mul_add, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_add, genMatrix_sq, genMatrix_mul_capMatrix]
  match_scalars <;> grind

/-- The matrix `m (1 + e_i) - κ σ_i` times `κ σ_i` is the identity. -/
theorem krammerGen_inv_mul (h : KrammerParams κ t q l m) (n : ℕ) (i : Fin (n - 1)) :
    ((m : R) • (1 + krammerCap κ t q m n i) - krammerGen κ t q n i) * krammerGen κ t q n i = 1 := by
  have hq := h.q_mul
  have hm := h.m_mul
  have hc := capScalar_mul κ t q m
  simp only [krammerGen, krammerCap, sub_mul, add_mul, one_mul, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_add, genMatrix_sq, capMatrix_mul_genMatrix]
  match_scalars <;> grind

/-- The braid relation for the matrices `κ σ_i`. -/
theorem krammerGen_braid (κ t q : Rˣ) {n : ℕ} (i j : Fin (n - 1)) (hij : j.val = i.val + 1) :
    krammerGen κ t q n i * krammerGen κ t q n j * krammerGen κ t q n i =
      krammerGen κ t q n j * krammerGen κ t q n i * krammerGen κ t q n j := by
  simp only [krammerGen, smul_mul_assoc, mul_smul_comm, smul_smul,
    genMatrix_braid (q : R) (t : R) hij.symm]

/-- Far commutation for the matrices `κ σ_i`. -/
theorem krammerGen_comm (κ t q : Rˣ) {n : ℕ} (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    krammerGen κ t q n i * krammerGen κ t q n j = krammerGen κ t q n j * krammerGen κ t q n i := by
  simp only [krammerGen, smul_mul_assoc, mul_smul_comm, smul_smul,
    genMatrix_comm (q : R) (t : R) hij]

/-- The first tangle relation for the matrices of the `e i`. -/
theorem krammerCap_krammerCap_krammerCap (h : KrammerParams κ t q l m) {n : ℕ}
    (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    krammerCap κ t q m n i * krammerCap κ t q m n j * krammerCap κ t q m n i =
      krammerCap κ t q m n i := by
  have hq := h.q_mul
  have hl := h.l_mul
  have hm := h.m_mul
  have hc := capScalar_mul κ t q m
  have hl' : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
  rcases hij with hij | hij
  · simp only [krammerCap, smul_mul_assoc, mul_smul_comm, smul_smul,
      capMatrix_capMatrix_capMatrix (q : R) (t : R) hij.symm]
    match_scalars
    grind
  · simp only [krammerCap, smul_mul_assoc, mul_smul_comm, smul_smul,
      capMatrix_capMatrix_capMatrix' (q : R) (t : R) hij.symm]
    match_scalars
    grind

/-- The second tangle relation for the matrices `κ σ_i` and the matrices of the `e i`. -/
theorem krammerGen_krammerGen_krammerCap (h : KrammerParams κ t q l m) {n : ℕ}
    (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    krammerGen κ t q n i * krammerGen κ t q n j * krammerCap κ t q m n i =
      krammerCap κ t q m n j * krammerCap κ t q m n i := by
  have hq := h.q_mul
  have hl := h.l_mul
  have hm := h.m_mul
  have hc := capScalar_mul κ t q m
  have hl' : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
  rcases hij with hij | hij
  · simp only [krammerGen, krammerCap, smul_mul_assoc, mul_smul_comm, smul_smul,
      capMatrix_succ_mul_capMatrix (q : R) (t : R) hij.symm]
    match_scalars
    grind
  · simp only [krammerGen, krammerCap, smul_mul_assoc, mul_smul_comm, smul_smul,
      capMatrix_mul_capMatrix_succ (q : R) (t : R) hij.symm]
    match_scalars
    grind

/-- The third tangle relation for the matrices `κ σ_i` and the matrices of the `e i`. -/
theorem krammerCap_krammerGen_krammerGen (h : KrammerParams κ t q l m) {n : ℕ}
    (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    krammerCap κ t q m n i * krammerGen κ t q n j * krammerGen κ t q n i =
      krammerCap κ t q m n i * krammerCap κ t q m n j := by
  have hq := h.q_mul
  have hl := h.l_mul
  have hm := h.m_mul
  have hc := capScalar_mul κ t q m
  have hl' : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
  rcases hij with hij | hij
  · simp only [krammerGen, krammerCap, smul_mul_assoc, mul_smul_comm, smul_smul,
      capMatrix_mul_capMatrix_succ' (q : R) (t : R) hij.symm]
    match_scalars
    grind
  · simp only [krammerGen, krammerCap, smul_mul_assoc, mul_smul_comm, smul_smul,
      capMatrix_succ_mul_capMatrix' (q : R) (t : R) hij.symm]
    match_scalars
    grind

/-- The matrix `κ σ_i` acts on the image of the matrix of `e i` by `l⁻¹`. -/
theorem krammerGen_mul_krammerCap (h : KrammerParams κ t q l m) (n : ℕ) (i : Fin (n - 1)) :
    krammerGen κ t q n i * krammerCap κ t q m n i = ((l⁻¹ : Rˣ) : R) • krammerCap κ t q m n i := by
  have hq := h.q_mul
  have hl := h.l_mul
  have hm := h.m_mul
  have hc := capScalar_mul κ t q m
  have hl' : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
  simp only [krammerGen, krammerCap, smul_mul_assoc, mul_smul_comm, smul_smul,
    genMatrix_mul_capMatrix]
  match_scalars
  grind

/-- The matrix of `e i` absorbs the matrix `κ σ_i` on the right, with the scalar `l⁻¹`. -/
theorem krammerCap_mul_krammerGen (h : KrammerParams κ t q l m) (n : ℕ) (i : Fin (n - 1)) :
    krammerCap κ t q m n i * krammerGen κ t q n i = ((l⁻¹ : Rˣ) : R) • krammerCap κ t q m n i := by
  have hq := h.q_mul
  have hl := h.l_mul
  have hm := h.m_mul
  have hc := capScalar_mul κ t q m
  have hl' : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
  simp only [krammerGen, krammerCap, smul_mul_assoc, mul_smul_comm, smul_smul,
    capMatrix_mul_genMatrix]
  match_scalars
  grind

/-- The untwisting relation between neighbours for the matrices `κ σ_i` and the matrices of the
`e i`. -/
theorem krammerCap_krammerGen_krammerCap (h : KrammerParams κ t q l m) {n : ℕ}
    (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    krammerCap κ t q m n i * krammerGen κ t q n j * krammerCap κ t q m n i =
      (l : R) • krammerCap κ t q m n i := by
  have hq := h.q_mul
  have hl := h.l_mul
  have hm := h.m_mul
  have hc := capScalar_mul κ t q m
  have hl' : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
  rcases hij with hij | hij
  · simp only [krammerGen, krammerCap, smul_mul_assoc, mul_smul_comm, smul_smul,
      capMatrix_genMatrix_capMatrix (q : R) (t : R) hij.symm]
    match_scalars
    grind
  · simp only [krammerGen, krammerCap, smul_mul_assoc, mul_smul_comm, smul_smul,
      capMatrix_genMatrix_capMatrix' (q : R) (t : R) hij.symm]
    match_scalars
    grind

/-- The matrix `κ σ_i` as an invertible matrix, with inverse `m (1 + e_i) - κ σ_i`. -/
def krammerUnit (h : KrammerParams κ t q l m) (n : ℕ) (i : Fin (n - 1)) :
    (Matrix (Pair n) (Pair n) R)ˣ where
  val := krammerGen κ t q n i
  inv := (m : R) • (1 + krammerCap κ t q m n i) - krammerGen κ t q n i
  val_inv := krammerGen_mul_inv h n i
  inv_val := krammerGen_inv_mul h n i

/-- The Lawrence–Krammer module as a module over the Birman–Murakami–Wenzl algebra, in matrix
form: the algebra map that sends the generator `g i` to the matrix `κ σ_i` and the generator
`e i` to the multiple `krammerCap` of the cup–cap matrix. -/
def krammerMatrix (h : KrammerParams κ t q l m) (n : ℕ) :
    CatLib.BMWAlgebra R l m n →ₐ[R] Matrix (Pair n) (Pair n) R :=
  lift l m (krammerUnit h n) (krammerCap κ t q m n)
    (fun _ => (add_sub_cancel _ _ : _ + (_ - _) = _))
    (fun i j hij => krammerGen_braid κ t q i j hij) (fun i j hij => krammerGen_comm κ t q i j hij)
    (fun i j hij => krammerCap_krammerCap_krammerCap h i j hij)
    (fun i j hij => krammerGen_krammerGen_krammerCap h i j hij)
    (fun i j hij => krammerCap_krammerGen_krammerGen h i j hij)
    (fun i => krammerGen_mul_krammerCap h n i) (fun i => krammerCap_mul_krammerGen h n i)
    (fun i j hij => krammerCap_krammerGen_krammerCap h i j hij)

/-- The matrix of the generator `g i` on the Lawrence–Krammer module is `κ σ_i`. -/
theorem krammerMatrix_g (h : KrammerParams κ t q l m) (n : ℕ) (i : Fin (n - 1)) :
    krammerMatrix h n (g l m i) = (κ : R) • genMatrix (q : R) (t : R) n i :=
  lift_g ..

/-- The matrix of the generator `e i` on the Lawrence–Krammer module is a multiple of the
cup–cap matrix. -/
theorem krammerMatrix_e (h : KrammerParams κ t q l m) (n : ℕ) (i : Fin (n - 1)) :
    krammerMatrix h n (e l m i) = capScalar κ t q m • capMatrix (q : R) (t : R) n i :=
  lift_e ..

/-- The Lawrence–Krammer module as a module over the Birman–Murakami–Wenzl algebra: the algebra
map from `CatLib.BMWAlgebra R l m n` to the endomorphisms of the free module on the pairs `(j, k)`,
`j < k < n`, that sends the generator `g i` to `κ` times the Lawrence–Krammer matrix of the
Artin generator `σ i`. -/
noncomputable def krammerAction (h : KrammerParams κ t q l m) (n : ℕ) :
    CatLib.BMWAlgebra R l m n →ₐ[R] Module.End R (Pair n → R) :=
  (Matrix.toLinAlgEquiv' : Matrix (Pair n) (Pair n) R ≃ₐ[R] _).toAlgHom.comp (krammerMatrix h n)

/-- The generator `g i` acts on the Lawrence–Krammer module by `κ σ_i`. -/
theorem krammerAction_g (h : KrammerParams κ t q l m) (n : ℕ) (i : Fin (n - 1)) :
    krammerAction h n (g l m i) = (κ : R) • Matrix.toLin' (genMatrix (q : R) (t : R) n i) := by
  rw [krammerAction, AlgHom.comp_apply, krammerMatrix_g]
  exact map_smul Matrix.toLin' _ _

/-- The generator `g i` acts on the Lawrence–Krammer module by `κ σ_i`, on vectors. -/
theorem krammerAction_g_apply (h : KrammerParams κ t q l m) (n : ℕ) (i : Fin (n - 1))
    (x : Pair n → R) :
    krammerAction h n (g l m i) x = (κ : R) • (genMatrix (q : R) (t : R) n i *ᵥ x) := by
  rw [krammerAction_g, LinearMap.smul_apply, Matrix.toLin'_apply]

/-- The generator `e i` acts on the Lawrence–Krammer module by a multiple of the cup–cap
matrix. -/
theorem krammerAction_e (h : KrammerParams κ t q l m) (n : ℕ) (i : Fin (n - 1)) :
    krammerAction h n (e l m i) =
      capScalar κ t q m • Matrix.toLin' (capMatrix (q : R) (t : R) n i) := by
  rw [krammerAction, AlgHom.comp_apply, krammerMatrix_e]
  exact map_smul Matrix.toLin' _ _

/-- The generator `e i` acts on the Lawrence–Krammer module by a multiple of the cup–cap
matrix, on vectors. -/
theorem krammerAction_e_apply (h : KrammerParams κ t q l m) (n : ℕ) (i : Fin (n - 1))
    (x : Pair n → R) :
    krammerAction h n (e l m i) x =
      capScalar κ t q m • (capMatrix (q : R) (t : R) n i *ᵥ x) := by
  rw [krammerAction_e, LinearMap.smul_apply, Matrix.toLin'_apply]

/-- The generator `e i` acts on the basis vector `v_{i,i+1}` of the Lawrence–Krammer module by
the loop value `δ`: the coordinate of index `(i, i + 1)` of its image is `δ`. -/
theorem krammerAction_e_apply_self (h : KrammerParams κ t q l m) (n : ℕ) (i : Fin (n - 1))
    (β : Pair n) (h1 : (β.1.1 : ℕ) = i) (h2 : (β.1.2 : ℕ) = i + 1) :
    krammerAction h n (e l m i) (Pi.single β 1) β = delta l m := by
  have hq := h.q_mul
  have hl := h.l_mul
  have hm := h.m_mul
  have hc := capScalar_mul κ t q m
  have hl' : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
  have hm' : (m : R) * ((m⁻¹ : Rˣ) : R) = 1 := Units.mul_inv m
  rw [krammerAction_e_apply, Matrix.mulVec_single_one, Pi.smul_apply, Matrix.col_apply,
    capMatrix, Matrix.of_apply, ite_eq_left (by rw [h1, h2]), capCoeff,
    ite_eq_left ⟨h1.symm, by rw [h2]⟩, delta, smul_eq_mul]
  grind

/-- If the loop value `δ` is not zero, the generator `e i` does not act by zero on the
Lawrence–Krammer module. -/
theorem krammerAction_e_ne_zero (h : KrammerParams κ t q l m) (hδ : delta l m ≠ 0) (n : ℕ)
    (i : Fin (n - 1)) : krammerAction h n (e l m i) ≠ 0 := by
  intro h0
  have hi := i.isLt
  have := krammerAction_e_apply_self h n i
    ⟨(⟨i, by omega⟩, ⟨i + 1, by omega⟩), Fin.mk_lt_mk.2 (Nat.lt_succ_self _)⟩ rfl rfl
  rw [h0] at this
  exact hδ this.symm

end CatLib.BMWAlgebra

/-!
# Maps from the Lawrence–Krammer module to the Birman–Murakami–Wenzl algebra

With the parameters of Zinno's theorem (`CatLib.BMWAlgebra.KrammerParams`), the rescaled generators
`κ⁻¹ g i` and `q² t m κ e i` of the Birman–Murakami–Wenzl algebra form a Krammer family
(`LawrenceKrammer.KrammerFamily`). By the universal property of the Lawrence–Krammer module,
every element `y = e 0 * y₀` of the algebra with `g i * y = κ y` for all `i ≥ 2` is therefore
the image of the basis vector `v_{0,1}` under a linear map `CatLib.BMWAlgebra.krammerLift` from the
Lawrence–Krammer module to the algebra which intertwines the action `CatLib.BMWAlgebra.krammerAction`
of the generators `g i` on the module and left multiplication by them (`CatLib.BMWAlgebra.krammerLift_g`).
-/

namespace CatLib.BMWAlgebra

open LawrenceKrammer

open scoped Matrix

variable {R : Type*} [CommRing R]

/-- The rescaled crossing generators `κ⁻¹ g i` of the Birman–Murakami–Wenzl algebra on `n`
strands, as a family of units indexed by all natural numbers: the members of index
`i ≥ n - 1` are `1`. -/
def krammerS (κ l m : Rˣ) (n : ℕ) (i : ℕ) : (CatLib.BMWAlgebra R l m n)ˣ :=
  if h : i < n - 1 then
    Units.map (algebraMap R (CatLib.BMWAlgebra R l m n) : R →* CatLib.BMWAlgebra R l m n) κ⁻¹ * g l m ⟨i, h⟩
  else 1

/-- The rescaled cup–cap generators `q² t m κ e i` of the Birman–Murakami–Wenzl algebra on `n`
strands, as a family indexed by all natural numbers: the members of index `i ≥ n - 1` are
`0`. -/
def krammerC (κ t q l m : Rˣ) (n : ℕ) (i : ℕ) : CatLib.BMWAlgebra R l m n :=
  if h : i < n - 1 then ((q ^ 2 * t * m * κ : Rˣ) : R) • e l m ⟨i, h⟩ else 0

variable {κ t q l m : Rˣ} {n : ℕ}

/-- The member `i < n - 1` of the family `krammerS` is `κ⁻¹ g i`. -/
theorem coe_krammerS {i : ℕ} (hi : i < n - 1) :
    (krammerS κ l m n i : CatLib.BMWAlgebra R l m n) =
      ((κ⁻¹ : Rˣ) : R) • (g l m ⟨i, hi⟩ : CatLib.BMWAlgebra R l m n) := by
  rw [krammerS, dite_eq_left hi, Units.val_mul, Algebra.smul_def]
  rfl

/-- The member `i < n - 1` of the family `krammerC` is `q² t m κ e i`. -/
theorem krammerC_of_lt {i : ℕ} (hi : i < n - 1) :
    krammerC κ t q l m n i = ((q : R) ^ 2 * t * m * κ) • e l m ⟨i, hi⟩ := by
  rw [krammerC, dite_eq_left hi, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]

/-- With the parameters of Zinno's theorem, the rescaled generators of the
Birman–Murakami–Wenzl algebra form a Krammer family. -/
theorem krammerFamily (h : KrammerParams κ t q l m) (n : ℕ) :
    KrammerFamily (q : R) (t : R) (krammerS κ l m n) (krammerC κ t q l m n) n := by
  have hq := h.q_mul
  have hl := h.l_mul
  have hm := h.m_mul
  have hκ : (κ : R) * ((κ⁻¹ : Rˣ) : R) = 1 := Units.mul_inv κ
  have hl' : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
  refine ⟨⟨fun i j hij hj => Units.ext ?_, fun i hi => Units.ext ?_⟩, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_,
    fun i j hij hj => ?_⟩
  · rw [Units.val_mul, Units.val_mul, coe_krammerS (show i < n - 1 by omega), coe_krammerS hj,
      smul_mul_smul_comm, smul_mul_smul_comm, g_comm l m ⟨i, _⟩ ⟨j, hj⟩ hij]
  · simp only [Units.val_mul, coe_krammerS (show i < n - 1 by omega), coe_krammerS hi,
      smul_mul_assoc, mul_smul_comm, g_braid l m ⟨i, _⟩ ⟨i + 1, hi⟩ rfl]
  · have hi' : i < n - 1 := by omega
    rw [coe_krammerS hi', krammerC_of_lt hi', smul_mul_smul_comm, g_mul_g,
      Algebra.algebraMap_eq_smul_one]
    simp only [smul_add, smul_sub, smul_smul]
    match_scalars <;> grind
  · have hi' : i < n - 1 := by omega
    rw [coe_krammerS hi', krammerC_of_lt hi', smul_mul_smul_comm, g_mul_e]
    simp only [smul_smul]
    match_scalars
    grind
  · have hi' : i < n - 1 := by omega
    have hi'' : i + 1 < n - 1 := by omega
    rw [coe_krammerS hi'', krammerC_of_lt hi']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
      e_g_e l m ⟨i, hi'⟩ ⟨i + 1, hi''⟩ (Or.inl rfl)]
    match_scalars
    grind
  · have hi' : i < n - 1 := by omega
    have hi'' : i + 1 < n - 1 := by omega
    rw [coe_krammerS hi', coe_krammerS hi'', krammerC_of_lt hi', krammerC_of_lt hi'']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
      g_g_e l m ⟨i, hi'⟩ ⟨i + 1, hi''⟩ (Or.inl rfl),
      e_g_g l m ⟨i + 1, hi''⟩ ⟨i, hi'⟩ (Or.inr rfl)]
    match_scalars
    grind
  · have hi' : i < n - 1 := by omega
    have hi'' : i + 1 < n - 1 := by omega
    rw [coe_krammerS hi', coe_krammerS hi'', krammerC_of_lt hi', krammerC_of_lt hi'']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
      g_g_e l m ⟨i, hi'⟩ ⟨i + 1, hi''⟩ (Or.inl rfl)]
    match_scalars
    grind
  · have hi' : i < n - 1 := by omega
    have hj' : j < n - 1 := by omega
    rw [coe_krammerS hi', krammerC_of_lt hj']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, g_e_comm l m ⟨i, hi'⟩ ⟨j, hj'⟩ hij,
      mul_comm]
  · have hi' : i < n - 1 := by omega
    have hj' : j < n - 1 := by omega
    rw [coe_krammerS hj', krammerC_of_lt hi']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, e_g_comm l m ⟨i, hi'⟩ ⟨j, hj'⟩ hij,
      mul_comm]

/-- The linear map from the Lawrence–Krammer module to the Birman–Murakami–Wenzl algebra that
sends the basis vector `v_{j,k}` to `s_{j-1} ⋯ s_0 s_{k-1} ⋯ s_1 y`, where `s_i = κ⁻¹ g i`; in
particular it sends `v_{0,1}` to `y`. -/
noncomputable def krammerLift (κ l m : Rˣ) (n : ℕ) (y : CatLib.BMWAlgebra R l m n) :
    (Pair n → R) →ₗ[R] CatLib.BMWAlgebra R l m n :=
  krammerMap R (krammerS κ l m n) y n

/-- The map `krammerLift` sends the basis vector `v_{0,1}` to `y`. -/
theorem krammerLift_single (y : CatLib.BMWAlgebra R l m n) (β : Pair n) (h0 : (β.1.1 : ℕ) = 0)
    (h1 : (β.1.2 : ℕ) = 1) : krammerLift κ l m n y (Pi.single β 1) = y := by
  rw [krammerLift, krammerMap_single, h0, h1, vec_zero_one]

/-- An element of the form `e 0 * y₀` is in the image of the member of index `0` of the family
`krammerC`. -/
theorem krammerC_zero_smul (hn : 0 < n - 1) (y₀ : CatLib.BMWAlgebra R l m n) :
    krammerC κ t q l m n 0 • (capScalar κ t q m • y₀) = e l m ⟨0, hn⟩ * y₀ := by
  rw [krammerC_of_lt hn, smul_eq_mul, smul_mul_smul_comm, mul_comm, capScalar_mul, one_smul]

/-- The map `krammerLift` attached to an element `y = e 0 * y₀` such that `g i * y = κ y` for
all `i ≥ 2` intertwines the action of the generator `g i` on the Lawrence–Krammer module and
left multiplication by `g i`. -/
theorem krammerLift_g (h : KrammerParams κ t q l m) {hn : 0 < n - 1} (y₀ : CatLib.BMWAlgebra R l m n)
    (hy : ∀ i : Fin (n - 1), 2 ≤ i.val →
      (g l m i : CatLib.BMWAlgebra R l m n) * (e l m ⟨0, hn⟩ * y₀) = (κ : R) • (e l m ⟨0, hn⟩ * y₀))
    (i : Fin (n - 1)) (x : Pair n → R) :
    krammerLift κ l m n (e l m ⟨0, hn⟩ * y₀) (krammerAction h n (g l m i) x) =
      g l m i * krammerLift κ l m n (e l m ⟨0, hn⟩ * y₀) x := by
  have hy' : ∀ i, 2 ≤ i → i + 1 < n → krammerS κ l m n i •
      (krammerC κ t q l m n 0 • (capScalar κ t q m • y₀)) =
        krammerC κ t q l m n 0 • (capScalar κ t q m • y₀) := by
    intro i hi hin
    have hi' : i < n - 1 := by omega
    rw [krammerC_zero_smul hn, Units.smul_def, coe_krammerS hi', smul_eq_mul, smul_mul_assoc,
      hy ⟨i, hi'⟩ hi, smul_smul, Units.inv_mul, one_smul]
  have key := (krammerFamily h n).krammerMap_mulVec (capScalar κ t q m • y₀) hy' i x
  rw [krammerC_zero_smul hn] at key
  rw [krammerAction_g_apply, map_smul, krammerLift, key, Units.smul_def, coe_krammerS i.isLt,
    smul_eq_mul, smul_mul_assoc, smul_smul, Units.mul_inv, one_smul]

end CatLib.BMWAlgebra
