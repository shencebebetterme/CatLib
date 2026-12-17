/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:40:53 +08:00
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # The total-degree obstruction, Example 3.2 of Burciu–Palcoux v2

Use the monomial bases of the polynomial Hochschild chain groups. A tensor
of monomials is a tuple of exponent triples. Multiplication of adjacent
factors adds exponents. Taking invariants after tensoring requires total
charge zero, whereas tensors over the invariant ring require charge zero
at every slot.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TotalDegree
open Finsupp
set_option maxHeartbeats 950000

abbrev Exp := ℕ × ℕ × ℕ
abbrev Two := Exp × Exp × Exp
abbrev Three := Exp × Exp × Exp × Exp
abbrev Four := Exp × Exp × Exp × Exp × Exp
abbrev Chain (I : Type) := I →₀ ℂ

variable {I : Type}

def b (i : I) : Chain I := single i 1

theorem on_basis {N : Type} [AddCommGroup N] [Module ℂ N] (f : I → N) (i : I) :
    Finsupp.lift N ℂ I f (b i) = f i := by
  exact congrFun ((Finsupp.lift N ℂ I).symm_apply_apply f) i

def boundary3 : Chain Three →ₗ[ℂ] Chain Two :=
  Finsupp.lift _ ℂ _ fun ⟨a,b₁,c,d⟩ =>
    b (a+b₁,c,d) - b (a,b₁+c,d) + b (a,b₁,c+d) - b (d+a,b₁,c)

def boundary4 : Chain Four →ₗ[ℂ] Chain Three :=
  Finsupp.lift _ ℂ _ fun ⟨a,b₁,c,d,e⟩ =>
    b (a+b₁,c,d,e) - b (a,b₁+c,d,e) + b (a,b₁,c+d,e) -
      b (a,b₁,c,d+e) + b (e+a,b₁,c,d)

theorem boundary_sq (x : Chain Four) : boundary3 (boundary4 x) = 0 := by
  suffices boundary3.comp boundary4 = 0 from LinearMap.congr_fun this x
  apply (Finsupp.lift (Chain Two) ℂ Four).symm.injective
  funext ⟨a,b₁,c,d,e⟩
  change boundary3 (boundary4 (b (a,b₁,c,d,e))) = 0
  simp only [boundary4,on_basis,map_add,map_sub,boundary3,add_assoc]
  abel

def degree : Three → Exp := fun ⟨a,b₁,c,d⟩ => a + b₁ + c + d
def neutral (x : Exp) : Prop := x.2.1 % 3 = x.2.2 % 3
def fromRing : Set Three := {p | neutral p.1 ∧ neutral p.2.1 ∧ neutral p.2.2.1 ∧ neutral p.2.2.2}

/-- Exponents of the braiding and twist relative to a primitive cube root.
In the reversed category the crossing exponent changes sign and the two
labels are exchanged. -/
def crossing (i j : ZMod 3) := i * j
def twist (i : ZMod 3) := i ^ 2

theorem charge_data :
    (∀ i j k, crossing i (j+k) = crossing i j + crossing i k) ∧
    (∀ i j k, crossing (i+j) k = crossing i k + crossing j k) ∧
    (∀ i j, twist (i+j) = twist i + twist j + crossing i j + crossing j i) ∧
    (∀ i, twist (-i) = twist i) ∧
    (∀ i, (∀ j, crossing i j + crossing j i = 0) → i = 0) ∧
    (∀ i j, crossing i j - crossing (-j) (-i) = 0) := by
  refine ⟨mul_add,add_mul,?_,?_,?_,?_⟩
  · intro i j
    unfold crossing twist
    ring
  · exact fun i => neg_sq i
  · intro i h
    have h' : (2 : ZMod 3) * i = 0 := by simpa [crossing,two_mul] using h 1
    have h'' := congrArg ((2 : ZMod 3) * ·) h'
    simpa only [← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul, mul_zero] using h''
  · intro i j
    simp [crossing,mul_comm]

theorem neutral_iff (x : Exp) :
    neutral x ↔ (x.2.1 : ZMod 3) + 2 * x.2.2 = 0 := by
  rw [neutral,← ZMod.natCast_eq_natCast_iff',show (2 : ZMod 3) = -1 by decide,
    neg_one_mul,← sub_eq_add_neg,sub_eq_zero]

theorem invariant_monomial (x : Exp) : neutral x ↔
    ∃ i j k l : ℕ, x = (i,3*j+l,3*k+l) := by
  rcases x with ⟨i,j,k⟩
  simp only [neutral,Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨i,j/3,k/3,j%3,rfl,by omega,by omega⟩
  · rintro ⟨a,b,c,d,_,hb,hc⟩
    omega

/-- Coefficient in the logarithmic volume form, restricted to weight w. -/
def det (x y z : Exp) : ℂ :=
  x.1 * ((y.2.1 : ℂ) * z.2.2 - y.2.2 * (z.2.1 : ℂ)) -
  x.2.1 * ((y.1 : ℂ) * z.2.2 - y.2.2 * (z.1 : ℂ)) +
  x.2.2 * ((y.1 : ℂ) * z.2.1 - y.2.1 * (z.1 : ℂ))

def detect (w : Exp) : Chain Three →ₗ[ℂ] ℂ :=
  Finsupp.lift _ ℂ _ fun p => if degree p = w then det p.2.1 p.2.2.1 p.2.2.2 else 0

theorem detects_no_boundary (w : Exp) (x : Chain Four) : detect w (boundary4 x) = 0 := by
  suffices (detect w).comp boundary4 = 0 from LinearMap.congr_fun this x
  apply (Finsupp.lift ℂ ℂ Four).symm.injective
  funext ⟨a,b₁,c,d,e⟩
  change detect w (boundary4 (b (a,b₁,c,d,e))) = 0
  have rot : e + (a + (b₁ + (c + d))) = a + (b₁ + (c + (d + e))) := by abel
  simp only [boundary4, on_basis,map_add,map_sub,detect,degree,add_assoc,rot]
  split_ifs <;> simp [det]
  ring

theorem detects_no_ring_chain {m a : ℕ} (ha : a ≤ 2) (x : Chain Three)
    (hx : x ∈ supported ℂ ℂ fromRing) : detect (m,a,a) x = 0 := by
  rw [detect,Finsupp.lift_apply,Finsupp.sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨_,h₁,h₂,h₃⟩ := (mem_supported ℂ x).mp hx hp
  rcases p with ⟨u,v,w,z⟩
  split_ifs with e
  · simp [degree,Prod.ext_iff] at e
    simp only [neutral] at h₁ h₂ h₃
    have hv : v.2.1 = v.2.2 := by omega
    have hw : w.2.1 = w.2.2 := by omega
    have hz : z.2.1 = z.2.2 := by omega
    simp [det,hv,hw,hz]
  · simp

def x₀ : Exp := (1,0,0)
def x₁ : Exp := (0,1,0)
def x₂ : Exp := (0,0,1)

def alt (f x y z : Exp) : Chain Three :=
  b (f,x,y,z) - b (f,x,z,y) - b (f,y,x,z) + b (f,y,z,x) + b (f,z,x,y) - b (f,z,y,x)

theorem alt_cycle (f x y z : Exp) : boundary3 (alt f x y z) = 0 := by
  simp only [alt,map_add,map_sub,boundary3,on_basis,add_comm]
  abel

theorem alt_degree (f x y z : Exp) :
    alt f x y z ∈ supported ℂ ℂ {p | degree p = f + x + y + z} := by
  unfold alt
  repeat' first | apply Submodule.add_mem | apply Submodule.sub_mem
  all_goals
    apply single_mem_supported
    simp only [Set.mem_ofPred_eq,degree]
  all_goals abel

theorem detects_alt (f : Exp) :
    detect (f + x₀ + x₁ + x₂) (alt f x₀ x₁ x₂) = 6 := by
  simp only [alt,map_sub,map_add,detect,on_basis,degree,add_assoc,add_left_comm,add_comm,ite_true]
  norm_num [det,x₀,x₁,x₂]

/-- A nonzero invariant homology class, even modulo *all* invariant-ring
chains and *all* boundaries in the ambient polynomial complex. -/
theorem example3_2 (m a : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a) (ha' : a ≤ 2) :
    ∃ c : Chain Three, c ∈ supported ℂ ℂ {p | degree p = (m,a,a) ∧ neutral (degree p)} ∧
      boundary3 c = 0 ∧ detect (m,a,a) c = 6 ∧
      ∀ r ∈ supported ℂ ℂ fromRing, ∀ z : Chain Four, c ≠ r + boundary4 z := by
  let f : Exp := (m-1,a-1,a-1)
  have e : f + x₀ + x₁ + x₂ = (m,a,a) := by
    simp [f,x₀,x₁,x₂,Prod.ext_iff]
    omega
  have h := alt_degree f x₀ x₁ x₂
  have h' := detects_alt f
  rw [e] at h h'
  refine ⟨alt f x₀ x₁ x₂,?_,alt_cycle ..,h',?_⟩
  · apply (mem_supported ℂ _).mpr
    intro p hp
    have he : degree p = (m,a,a) := (mem_supported ℂ _).mp h hp
    exact ⟨he,by rw [he]; rfl⟩
  intro r hr z eq
  rw [eq,map_add,detects_no_boundary,detects_no_ring_chain ha' r hr] at h'
  norm_num at h'

/-- The failure persists above any proposed total-degree threshold. -/
theorem unbounded (N : ℕ) :
    ∃ m a : ℕ, N < m + a + a ∧
      ∃ c : Chain Three, c ∈ supported ℂ ℂ {p | degree p = (m,a,a) ∧ neutral (degree p)} ∧
        boundary3 c = 0 ∧ detect (m,a,a) c = 6 ∧
        ∀ r ∈ supported ℂ ℂ fromRing, ∀ z : Chain Four, c ≠ r + boundary4 z :=
  ⟨N+1,1,by omega,example3_2 _ _ (by omega) le_rfl (by decide)⟩

end CatLib.Frobenius.TotalDegree
