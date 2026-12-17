/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:35:18 +08:00
-/
module

public import CatLib.NumberTheory.FixedIntegers
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Perm

/-! # The two abelian actions on four embeddings

A transitive abelian group acts regularly. After ordering the last three
indices, its action either preserves the signs of both within-pair
differences together, or reverses their product precisely on interchanging
the two pairs.
-/

@[expose] public section
namespace CatLib.QuarticPairing

def images (e g : Equiv.Perm (Fin 4)) (i j k l : Fin 4) : Prop :=
  g (e 0)=e i ∧ g (e 1)=e j ∧ g (e 2)=e k ∧ g (e 3)=e l

instance (e g : Equiv.Perm (Fin 4)) (i j k l : Fin 4) : Decidable (images e g i j k l) := by
  unfold images; infer_instance

def pairPattern (e g : Equiv.Perm (Fin 4)) (odd : Bool) : Prop :=
  images e g 0 1 2 3 ∨ images e g 1 0 3 2 ∨
  if odd then images e g 3 2 0 1 ∨ images e g 2 3 1 0
  else images e g 2 3 0 1 ∨ images e g 3 2 1 0

instance (e g : Equiv.Perm (Fin 4)) (odd : Bool) : Decidable (pairPattern e g odd) := by
  unfold pairPattern; cases odd <;> infer_instance

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem actions : ∀ a : Equiv.Perm (Fin 4), a 0=1 →
    ∀ b : Equiv.Perm (Fin 4), b 0=2 → ∀ c : Equiv.Perm (Fin 4), c 0=3 →
    a*b=b*a → a*c=c*a → b*c=c*b →
    ∃ e : Equiv.Perm (Fin 4), e 0=0 ∧ ∃ odd : Bool,
      pairPattern e 1 odd ∧ pairPattern e a odd ∧ pairPattern e b odd ∧ pairPattern e c odd := by
  decide +kernel

/-- The identity embedding keeps index zero under relabelling. The Boolean
distinguishes the cyclic action from the Klein four action. -/
theorem exists_pair_pattern {G : Type*} [Group G] (ρ : G →* Equiv.Perm (Fin 4))
    (transitive : ∀ i j, ∃ σ, ρ σ i=j) (comm : ∀ σ τ, Commute (ρ σ) (ρ τ)) :
    ∃ e : Equiv.Perm (Fin 4), e 0=0 ∧ ∃ odd : Bool, ∀ σ, pairPattern e (ρ σ) odd := by
  choose g move using transitive 0
  have eq {σ τ : G} (same : ρ σ 0 = ρ τ 0) : ρ σ=ρ τ := by
    ext i
    have one := Equiv.congr_fun (comm σ (g i)).eq 0
    have two := Equiv.congr_fun (comm τ (g i)).eq 0
    simp only [Equiv.Perm.mul_apply,move] at one two
    rw [one,two,same]
  obtain ⟨e,e0,odd,id,a,b,c⟩ := actions _ (move 1) _ (move 2) _ (move 3)
    (comm _ _).eq (comm _ _).eq (comm _ _).eq
  refine ⟨e,e0,odd,fun σ => ?_⟩
  generalize h : ρ σ 0 = j
  fin_cases j
  · rw [eq (τ := 1) (by simpa using h), map_one]
    exact id
  · exact eq (h.trans (move 1).symm) ▸ a
  · exact eq (h.trans (move 2).symm) ▸ b
  · exact eq (h.trans (move 3).symm) ▸ c


theorem pair_invariants {R : Type*} [CommRing R] (x : Fin 4 → R)
    (e g : Equiv.Perm (Fin 4)) (odd : Bool) (p : pairPattern e g odd)
    (σ : R →+* R) (move : ∀ i, σ (x i) = x (g i)) :
    let a:=x (e 0); let b:=x (e 1); let c:=x (e 2); let d:=x (e 3)
    let y:=(a-b)*(c-d)
    σ (a*b+c*d)=a*b+c*d ∧ if odd then
      σ (y*(a+b-c-d))=y*(a+b-c-d) ∧ σ (y*(a*b-c*d))=y*(a*b-c*d)
    else σ y=y := by
  cases odd <;> simp only [pairPattern,Bool.false_eq_true,ite_false,ite_true] at p ⊢
  all_goals rcases p with p | p | p | p
  all_goals obtain ⟨h0,h1,h2,h3⟩ := p
  all_goals simp only [map_add,map_mul,map_sub,move,h0,h1,h2,h3]
  all_goals repeat' first | constructor | ring

/-- The action gives an integer sum of the two pair products and the
integer square-root witnesses for either J or both J times the
squared differences of pair sums and pair products. -/
theorem integral_pair_discriminants (ρ : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm (Fin 4))
    (transitive : ∀ i j, ∃ σ, ρ σ i=j) (comm : ∀ σ τ, Commute (ρ σ) (ρ τ))
    (x : Fin 4 → ℂ) (integral : ∀ i, IsIntegral ℤ (x i))
    (move : ∀ σ i, σ (x i) = x (ρ σ i)) :
    ∃ e : Equiv.Perm (Fin 4), e 0=0 ∧
      let a:=x (e 0); let b:=x (e 1); let c:=x (e 2); let d:=x (e 3)
      let y:=(a-b)*(c-d)
      (∃ z : ℤ, (z:ℂ)=a*b+c*d) ∧
      ((∃ m : ℤ, (m:ℂ)=y) ∨ (∃ m : ℤ, (m:ℂ)=y*(a+b-c-d)) ∧ (∃ n : ℤ, (n:ℂ)=y*(a*b-c*d))) := by
  obtain ⟨e,e0,odd,patterns⟩ := exists_pair_pattern ρ transitive comm
  refine ⟨e,e0,?_⟩
  let a := x (e 0); let b := x (e 1); let c := x (e 2); let d := x (e 3)
  let y := (a-b)*(c-d)
  have ia : IsIntegral ℤ a := integral _
  have ib : IsIntegral ℤ b := integral _
  have ic : IsIntegral ℤ c := integral _
  have id : IsIntegral ℤ d := integral _
  have iy : IsIntegral ℤ y := (ia.sub ib).mul (ic.sub id)
  have descent := fun σ => pair_invariants x e (ρ σ) odd (patterns σ) σ.toRingHom (move σ)
  refine ⟨integer_of_fixed_complex ((ia.mul ib).add (ic.mul id)) (fun σ => (descent σ).1),?_⟩
  cases odd
  · exact Or.inl (integer_of_fixed_complex iy (fun σ => (descent σ).2))
  · exact Or.inr ⟨integer_of_fixed_complex (iy.mul (((ia.add ib).sub ic).sub id)) (fun σ => (descent σ).2.1),
      integer_of_fixed_complex (iy.mul ((ia.mul ib).sub (ic.mul id))) (fun σ => (descent σ).2.2)⟩

end CatLib.QuarticPairing
