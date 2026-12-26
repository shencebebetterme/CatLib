/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:43:41 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.Skew.FreeOrbit
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic.FinCases

/-! # Right centers of simple tensor generators need not be central -/

@[expose] public section
noncomputable section
namespace CatLib.SkewHopf.Functions.OrbitFailure
open CategoryTheory FiniteModuleRep Equiv HopfAlgebra
open scoped FiniteFunctions
set_option backward.isDefEq.respectTransparency false

abbrev F := Multiplicative (ZMod 2)
abbrev G := Perm (Fin 4)

def s : G := swap 0 1
def p : G := swap 0 1 * swap 1 2 * swap 2 3
def t : F := Multiplicative.ofAdd 1

lemma casesF (f : F) : f = 1 ∨ f = t := by
  rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) f.toAdd with h|h
  · exact Or.inl (Multiplicative.toAdd.injective h)
  · exact Or.inr (Multiplicative.toAdd.injective h)

def σ (f : F) : G := if f = 1 then 1 else s

lemma σ_mul (f g : F) : σ (f*g) = σ f * σ g := by
  rcases casesF f with rfl|rfl <;> rcases casesF g with rfl|rfl <;>
    simp [σ,show t*t = 1 by decide,show t ≠ 1 by decide,s]

scoped instance : MulDistribMulAction F G where
  smul f x := σ f * x * (σ f)⁻¹
  one_smul x := by change σ 1 * x * (σ 1)⁻¹ = x; simp [σ]
  mul_smul f g x := by
    change σ (f*g) * x * (σ (f*g))⁻¹ = σ f * (σ g * x * (σ g)⁻¹) * (σ f)⁻¹
    simp [σ_mul,mul_assoc]
  smul_one f := by change σ f * 1 * (σ f)⁻¹ = 1; simp
  smul_mul f x y := by
    change σ f * (x*y) * (σ f)⁻¹ = σ f * x * (σ f)⁻¹ * (σ f * y * (σ f)⁻¹)
    simp [mul_assoc]

theorem free : Function.Injective (fun f : F => f • p) := by
  have ne : (1 : F) • p ≠ t • p := fun h =>
    (show ((1 : F) • p) 0 ≠ (t • p) 0 by decide) (congrArg (· 0) h)
  intro f g h
  rcases casesF f with rfl|rfl <;> rcases casesF g with rfl|rfl
  · rfl
  · exact (ne h).elim
  · exact (ne h.symm).elim
  · rfl

theorem generated : Subgroup.closure (Set.range fun f : F => f • p) = ⊤ := by
  let S := Subgroup.closure (Set.range fun f : F => f • p)
  have a : p ∈ S := Subgroup.subset_closure ⟨1, one_smul _ _⟩
  have b : t • p ∈ S := Subgroup.subset_closure ⟨t,rfl⟩
  have full : (⊤ : Submonoid G) ≤ S.toSubmonoid := by
    rw [← Perm.mclosure_swap_castSucc_succ 3, Submonoid.closure_le]
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · suffices swap (0 : Fin 4) 1 ∈ S from this
      rw [show swap (0 : Fin 4) 1 = p * (t • p) * p by ext i; fin_cases i <;> decide]
      exact S.mul_mem (S.mul_mem a b) a
    · suffices swap (1 : Fin 4) 2 ∈ S from this
      rw [show swap (1 : Fin 4) 2 = p * p * (t • p) by ext i; fin_cases i <;> decide]
      exact S.mul_mem (S.mul_mem a a) b
    · suffices swap (2 : Fin 4) 3 ∈ S from this
      rw [show swap (2 : Fin 4) 3 = p * (t • p) * (t • p) * (t • p) * p by
        ext i; fin_cases i <;> decide]
      exact S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem a b) b) b) a
  exact top_unique fun x _ => full (Submonoid.mem_top x)

variable (k : Type) [Field k]

/-- The indicator of permutations sending 0 to 3. -/
def q (x : G) : k := if x⁻¹ 3 = 0 then 1 else 0

theorem q_mem : q k ∈ shifts k p F := by
  intro f x
  have h : (f • p)⁻¹ 3 = p⁻¹ 3 := by rcases casesF f with rfl|rfl <;> decide
  unfold q
  rw [mul_inv_rev,mul_inv_rev,Perm.mul_apply,Perm.mul_apply,h]

theorem noncentral :
    ¬ shiftAlgebra k (F := F) p ≤ Subalgebra.center k (SkewMonoidAlgebra (G → k) F) := by
  apply shift_not_central k p (q k) (q_mem k) t p⁻¹
  simp [q,show (t • p) 3 ≠ 0 by decide,show p 3 = 0 by decide]

local notation "H" => SkewMonoidAlgebra (G → k) F

theorem dimension : Module.finrank k (H) = 48 := by
  rw [(SkewMonoidAlgebra.coeffLinearEquiv (S := k) (k := G → k) (G := F)).finrank_eq,
    Module.finrank_finsupp,Module.finrank_pi]
  unfold F G
  rw [Fintype.card_multiplicative,ZMod.card,Fintype.card_perm,Fintype.card_fin]
  rfl

/-- Categorical faithfulness does not imply centrality of a right coideal
in the right center, even for a simple module over a semisimple Hopf algebra. -/
theorem counterexample [CharZero k] [IsAlgClosed k] :
    let := semisimple k (F := F) (G := G)
    let := finiteRigid (k := k) («H» := H)
    let X := orbit k (F := F) p
    let A := shiftAlgebra k (F := F) p
    IsSemisimpleRing (H) ∧ Module.finrank k (H) = 48 ∧
      Simple X ∧ IsTensorGenerator X ∧ IsRightCoidealSubalgebra A ∧
      A ≤ rightCenter X ∧ ¬ A ≤ Subalgebra.center k (H) := by
  exact ⟨semisimple k,dimension k,simple k p free,generates k p generated,
    shift_coideal k p,shift_le k p,noncentral k⟩

end CatLib.SkewHopf.Functions.OrbitFailure
