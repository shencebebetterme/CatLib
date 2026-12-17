/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:26:25 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerWeights
public import Mathlib.LinearAlgebra.StdBasis

/-! # Quantum representations from short root strings

Each arrow is zero, a basis vector, or a quantum integer [2] times a
basis vector. These arrows represent all the ordinary generators.
A path records its endpoint and the exponent of [2], so its value
is independent of the parameter. The path identities below suffice
for all relations of a Cartan matrix with single and double bonds.
They also determine the second divided powers without division.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Lusztig
set_option backward.isDefEq.respectTransparency false

/-- A graph on the basis vectors. A state `some (b,n)` means [2]ⁿ times
the vector `b`; `none` means zero. The local parameter for [2] is that
of the distinguished short node. -/
structure ShortGraph (ι Ω : Type) where
  short : ι
  label : Ω → ι → ℤ
  arrow : Half → ι → Ω → Option (Ω × ℕ)

namespace ShortGraph
variable {ι Ω : Type} (p : ShortGraph ι Ω)

abbrev State (Ω : Type) := Option (Ω × ℕ)

def scale (m : ℕ) : State Ω → State Ω
  | none => none
  | some (b,n) => some (b,m+n)

def step (s : Half) (i : ι) : State Ω → State Ω
  | none => none
  | some (a,n) => scale n (p.arrow s i a)

def square (s : Half) (i : ι) (a : Ω) := p.step s i (p.arrow s i a)

/-- The divided-power column retains only the endpoint. -/
def second (s : Half) (i : ι) (a : Ω) : State Ω :=
  (p.square s i a).map fun b => (b.1,0)

/-- A check for a multiple by the local quantum integer [2]. -/
abbrev Scaled (d : ι → ℕ) (i : ι) (x y : State Ω) : Prop :=
  x = none ∧ y = none ∨ d i = d p.short ∧ y = scale 1 x

/-- The commutator evaluates to the quantum integer of the weight. -/
abbrev Commutator (d : ι → ℕ) (i : ι) (a : Ω) : Prop :=
  let ef := p.step .pos i (p.arrow .neg i a)
  let fe := p.step .neg i (p.arrow .pos i a)
  let z := p.label a i
  (z = 0 ∧ ef = fe) ∨
  (z = 1 ∧ ef = some (a,0) ∧ fe = none) ∨
  (z = -1 ∧ ef = none ∧ fe = some (a,0)) ∨
  (z = 2 ∧ d i = d p.short ∧ ef = some (a,1) ∧ fe = none) ∨
  (z = -2 ∧ d i = d p.short ∧ ef = none ∧ fe = some (a,1))

/-- For a single bond, at most one of the two outer terms is nonzero.
For a double bond the middle terms vanish separately. -/
abbrev Bond (d : ι → ℕ) (A : Matrix ι ι ℤ) (s : Half) (i j : ι) (a : Ω) : Prop :=
  let x := p.step s i
  let y := p.step s j
  let u := p.arrow s i a
  let v := p.arrow s j a
  let l := x (x v)
  let m := x (y u)
  let r := y (x u)
  (A i j = 0 ∧ x v = y u) ∨
  (A i j = -1 ∧ (l = none ∧ p.Scaled d i m r ∨ r = none ∧ p.Scaled d i m l)) ∨
  (A i j = -2 ∧ x m = none ∧ x r = none)

/-- Parameter-free checks on paths of length at most four. -/
structure Valid (d : ι → ℕ) (A : Matrix ι ι ℤ) : Prop where
  coord : ∀ s i a, ∀ j, ((p.arrow s i a).map (fun b => p.label b.1 j)) =
    (p.arrow s i a).map (fun _ => p.label a j +
      match s with | .pos => A j i | .neg => -A j i)
  twice : ∀ s i a, p.Scaled d i (p.second s i a) (p.square s i a)
  cube : ∀ s i a, p.step s i (p.square s i a) = none
  comm : ∀ i a, p.Commutator d i a
  cross : ∀ i j, i ≠ j → ∀ a, p.step .pos i (p.arrow .neg j a) = p.step .neg j (p.arrow .pos i a)
  bond : ∀ s i j, i ≠ j → ∀ a, p.Bond d A s i j a

variable {k : Type} [Field k] (D : Datum k ι)

def two : k := quantumInteger k (D.param p.short) 2

def vector (R : Type) [CommRing R] [Fintype Ω] (u : R) : State Ω → Ω → R
  | none => 0
  | some (a,n) => u ^ n • Pi.basisFun R Ω a

variable [Fintype Ω]

theorem vector_scale (m : ℕ) (x : State Ω) :
    vector k (p.two D) (scale m x) = p.two D ^ m • vector k (p.two D) x := by
  cases x <;> simp [vector, scale, pow_add, smul_smul]

theorem vector_scaled {i : ι} {x y : State Ω} (h : p.Scaled D.d i x y) :
    vector k (p.two D) y = quantumInteger k (D.param i) 2 • vector k (p.two D) x := by
  rcases h with ⟨rfl,rfl⟩ | ⟨e,rfl⟩
  · simp [vector]
  · rw [vector_scale, pow_one]
    simp only [two, Datum.param, e]

def op (s : Half) (i : ι) : Module.End k (Ω → k) :=
  (Pi.basisFun k Ω).constr k fun a => vector k (p.two D) (p.arrow s i a)

theorem op_basis (s : Half) (i : ι) (a : Ω) :
    p.op D s i (Pi.basisFun k Ω a) = vector k (p.two D) (p.arrow s i a) :=
  (Pi.basisFun k Ω).constr_basis k _ _

theorem op_vector (s : Half) (i : ι) (x : State Ω) :
    p.op D s i (vector k (p.two D) x) = vector k (p.two D) (p.step s i x) := by
  rcases x with _ | ⟨a,n⟩
  · simp [step, vector]
  rw [vector, map_smul, op_basis, step, vector_scale]

theorem op_sq_basis (s : Half) (i : ι) (a : Ω) :
    (p.op D s i ^ 2) (Pi.basisFun k Ω a) = vector k (p.two D) (p.square s i a) := by
  rw [sq, Module.End.mul_apply, op_basis, op_vector]; rfl

variable (h : p.Valid D.d D.A)
include h

theorem op_cube (s : Half) (i : ι) : p.op D s i ^ 3 = 0 := by
  apply (Pi.basisFun k Ω).ext
  intro a
  rw [pow_succ', Module.End.mul_apply, op_sq_basis, op_vector, h.cube, vector, LinearMap.zero_apply]

private theorem cross {i j : ι} (hij : i ≠ j) :
    p.op D .pos i * p.op D .neg j = p.op D .neg j * p.op D .pos i := by
  apply (Pi.basisFun k Ω).ext
  intro a
  simp only [Module.End.mul_apply, op_basis, op_vector, h.cross i j hij]

omit h [Fintype Ω] in
/-- One coefficient suffices for the full single-bond Serre relation. -/
private theorem serre_one (i : ι) (X Y : Module.End k (Ω → k)) :
    serre (D.param i) 1 X Y =
      X ^ 2 * Y - quantumInteger k (D.param i) 2 • (X * Y * X) + Y * X ^ 2 := by
  rw [serre_expansion]
  simp [Finset.sum_range_succ, choose_one, sub_eq_add_neg]

private theorem serre_two (s : Half) (i j : ι) (hij : i ≠ j) (he : D.A i j = -2) :
    serre (D.param i) 2 (p.op D s i) (p.op D s j) = 0 := by
  rw [serre_expansion]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h₁ : 3 ≤ 2 + 1 - l
  · rw [pow_eq_zero_of_le h₁ (p.op_cube D h s i), zero_mul, zero_mul, smul_zero]
  by_cases h₂ : 3 ≤ l
  · rw [pow_eq_zero_of_le h₂ (p.op_cube D h s i), mul_zero, smul_zero]
  apply (Pi.basisFun k Ω).ext
  intro a
  have hb := h.bond s i j hij a
  simp [Bond, he] at hb
  rcases (show l = 1 ∨ l = 2 by omega) with rfl | rfl
  · rw [show 2 + 1 - 1 = 2 by rfl, pow_one (p.op D s i), sq (p.op D s i)]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, op_basis, op_vector, hb.1]
    rw [vector, smul_zero, LinearMap.zero_apply]
  · rw [show 2 + 1 - 2 = 1 by rfl, pow_one (p.op D s i), sq (p.op D s i)]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, op_basis, op_vector, hb.2]
    rw [vector, smul_zero, LinearMap.zero_apply]

private theorem op_serre (s : Half) (i j : ι) (hij : i ≠ j) :
    serre (D.param i) (D.mult i j) (p.op D s i) (p.op D s j) = 0 := by
  rw [Datum.mult]
  by_cases he : D.A i j = 0
  · have e : p.op D s i * p.op D s j = p.op D s j * p.op D s i := by
      apply (Pi.basisFun k Ω).ext
      intro a
      have hb := h.bond s i j hij a
      simp [Bond, he] at hb
      rw [Module.End.mul_apply, Module.End.mul_apply, op_basis, op_basis, op_vector, op_vector, hb]
    rw [he, show (- (0 : ℤ)).toNat = 0 by rfl, serre, adString_succ, adString_zero, bracket, e]
    simp
  by_cases hf : D.A i j = -1
  · rw [hf, show (- (-1 : ℤ)).toNat = 1 by rfl, serre_one]
    apply (Pi.basisFun k Ω).ext
    intro a
    have hb := h.bond s i j hij a
    simp [Bond, hf] at hb
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, sq,
      Module.End.mul_apply, op_basis, op_vector, LinearMap.zero_apply]
    rcases hb with ⟨hl,hr⟩ | ⟨hr,hl⟩
    · rw [hl, vector, p.vector_scaled D hr, zero_sub, neg_add_cancel]
    · rw [hr, vector, p.vector_scaled D hl, sub_self, add_zero]
  by_cases hg : D.A i j = -2
  · rw [hg]
    exact p.serre_two D h s i j hij hg
  apply (Pi.basisFun k Ω).ext
  intro a
  have hb := h.bond s i j hij a
  simp [Bond, he, hf, hg] at hb

omit h in
def diagonal (i : ι) (q : kˣ) : Module.End k (Ω → k) :=
  (Pi.basisFun k Ω).constr k fun a => weight q (p.label a i) • Pi.basisFun k Ω a

omit h in
theorem diagonal_basis (i : ι) (q : kˣ) (a : Ω) :
    p.diagonal i q (Pi.basisFun k Ω a) = weight q (p.label a i) • Pi.basisFun k Ω a :=
  (Pi.basisFun k Ω).constr_basis k _ _

omit h in
private theorem diagonal_inv (i : ι) (q : kˣ) :
    p.diagonal i q * p.diagonal i q⁻¹ = 1 := by
  apply (Pi.basisFun k Ω).ext
  intro a
  rw [Module.End.mul_apply, diagonal_basis, map_smul, diagonal_basis,
    smul_smul, weight_inv, ← weight_add, neg_add_cancel, weight_zero,
    one_smul, Module.End.one_apply]

omit [Fintype Ω] in
theorem coord {s : Half} {i : ι} {a b : Ω} {n : ℕ} (e : p.arrow s i a = some (b,n)) :
    p.label b = p.label a + displacement D s i 1 := by
  funext j
  have hc := h.coord s i a j
  cases s <;> simpa [e, displacement] using hc

private theorem diagonal_op (s : Half) (i j : ι) :
    p.diagonal i (D.param i) * p.op D s j = weight (D.param i) (displacement D s j 1 i) •
      (p.op D s j * p.diagonal i (D.param i)) := by
  apply (Pi.basisFun k Ω).ext
  intro a
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
    diagonal_basis, map_smul, op_basis]
  rcases e : p.arrow s j a with _ | ⟨b,n⟩
  · simp [vector]
  rw [vector, map_smul, diagonal_basis, p.coord D h e, Pi.add_apply, weight_add]
  simp only [smul_smul, mul_comm, mul_left_comm]

private theorem commutator (i : ι) :
    p.op D .pos i * p.op D .neg i - p.op D .neg i * p.op D .pos i =
      D.coeff i • (p.diagonal i (D.param i) - p.diagonal i (D.param i)⁻¹) := by
  have e (b : ℤ) : D.coeff i * (weight (D.param i) b - weight (D.param i) (-b)) =
      quantumInteger k (D.param i) b := by
    rw [quantumInteger, weight_eq, weight_eq, Datum.coeff, div_eq_mul_inv, mul_comm]
  have z (q : kˣ) : quantumInteger k q 0 = 0 := by simp [quantumInteger]
  apply (Pi.basisFun k Ω).ext
  intro a
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply,
    diagonal_basis, diagonal_basis, weight_inv, ← sub_smul, smul_smul, e]
  simp only [Module.End.mul_apply, op_basis, op_vector]
  rcases h.comm i a with ⟨ha,hb⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ |
    ⟨ha,hd,hb,hc⟩ | ⟨ha,hd,hb,hc⟩
  · rw [ha, hb, sub_self, z, zero_smul]
  · simp [ha, hb, hc, vector, quantumInteger_one]
  · simp [ha, hb, hc, vector, quantumInteger_neg, quantumInteger_one]
  · simp [ha, hb, hc, vector, two, Datum.param, hd]
  · simp [ha, hb, hc, vector, two, Datum.param, hd, quantumInteger_neg]

def generator : Generator ι → Module.End k (Ω → k)
  | .E i => p.op D .pos i
  | .F i => p.op D .neg i
  | .K i => p.diagonal i (D.param i)
  | .Kinv i => p.diagonal i (D.param i)⁻¹

theorem relations : Relations D (p.generator D) where
  inv_right i := p.diagonal_inv i (D.param i)
  inv_left i := by simpa [generator] using p.diagonal_inv i (D.param i)⁻¹
  torus i j := by
    apply (Pi.basisFun k Ω).ext
    intro a
    simp only [generator, Module.End.mul_apply, diagonal_basis, map_smul, smul_smul]
    rw [mul_comm]
  pos i j := by simpa [generator, Datum.w, displacement] using p.diagonal_op D h .pos i j
  neg i j := by
    rw [D.w_inv, weight_inv]
    simpa [generator, displacement] using p.diagonal_op D h .neg i j
  comm i := p.commutator D h i
  cross _ _ hij := p.cross D h hij
  serreE := p.op_serre D h .pos
  serreF := p.op_serre D h .neg

def action : U D →ₐ[k] Module.End k (Ω → k) := lift D _ (p.relations D h)

@[simp] theorem action_gen (i : Generator ι) :
    p.action D h (gen D i) = p.generator D i := lift_gen _ _ _ _

end ShortGraph
end CatLib.QuantumGroup
