/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:39:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.OrbitSums

/-! # Periodicity of simple constituents in all characteristics

Distinct simple orbits would contribute independent families of vector
coefficients in a space of bounded dimension. The argument does not
compare characters across different characteristics.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000

open Module
variable {G H K V W D : Type} [Group G] [Group H] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype D] [DecidableEq D] {L : MRep G D K}
    {ρ : Representation K G V} {τ : Representation K G W} {j : H →* G}

/-- Surjectivity suffices for pulling back a simple action. -/
theorem simple_comp (s : ρ.IsIrreducible) (a : Surjective j) :
    Representation.IsIrreducible (ρ.comp j) := by
  have := Orbit.nontrivial_space s
  have : Nontrivial (Subrepresentation (ρ.comp j)) :=
    ⟨⊥,⊤,fun e => bot_ne_top (α := Submodule K V) (Subrepresentation.ext_iff.mp e)⟩
  refine ⟨fun U => ?_⟩
  let T : Subrepresentation ρ :=
    ⟨U.toSubmodule,fun g => by obtain ⟨h,rfl⟩ := a g; exact U.apply_mem_toSubmodule h⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top T with e|e
  · exact Or.inl (Subrepresentation.ext (congrArg (Subrepresentation.toSubmodule (ρ := ρ)) e))
  · exact Or.inr (Subrepresentation.ext (congrArg (Subrepresentation.toSubmodule (ρ := ρ)) e))

namespace Orbit

def evaluate (L : MRep G D K) (V : Type) [AddCommGroup V] [Module K V] :
    (Matrix D D K →ₗ[K] V) →ₗ[K] (G → V) :=
  LinearMap.pi fun g => LinearMap.applyₗ (R := K) (L g)

theorem mem (c : Coefficients L ρ) (x : V) :
    column ρ x ∈ (evaluate L V).range := by
  obtain ⟨q,e⟩ := c
  refine ⟨(LinearMap.applyₗ (R := K) x).comp q,funext fun g => ?_⟩
  change q (L g) x = ρ g x
  rw [e]

variable (B : ℕ → Representation K G V)
    (c : ∀ n, Coefficients L (B n)) (s : ∀ n, (B n).IsIrreducible)

include c s in
theorem relation [FiniteDimensional K V] :
    ∃ n, ¬ Injective (rows B n) := by
  let E := (evaluate L V).range
  let n := finrank K E + 1
  have m (x : Fin n → V) : rows B n x ∈ E := by
    rw [rows,LinearMap.sum_apply]
    exact E.sum_mem (fun i _ => mem (c _) (x i))
  refine ⟨n,fun h => ?_⟩
  have t : Injective ((rows B n).codRestrict E m) := fun _ _ e =>
    h (congrArg Subtype.val e)
  have k := LinearMap.finrank_le_finrank_of_injective t
  rw [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at k
  have := nontrivial_space (s 0)
  exact Nat.not_succ_le_self _ ((Nat.le_mul_of_pos_right n Module.finrank_pos).trans k)

include c s in
theorem equal_pair [FiniteDimensional K V] :
    ∃ i n : ℕ, i < n ∧ ∃ U : End K V, IsUnit U ∧ ∀ g, U * B n g = B i g * U := by
  have h := relation B c s
  have p := Nat.find_spec h
  have e : Nat.find h ≠ 0 := by
    intro t
    rw [t] at p
    exact p (fun _ _ _ => Subsingleton.elim _ _)
  obtain ⟨n,d⟩ := Nat.exists_eq_succ_of_ne_zero e
  have a : Injective (rows B n) := not_not.mp (Nat.find_min h (show n < Nat.find h by omega))
  rw [d] at p
  obtain ⟨i,w⟩ := repetition B (s n) a p
  exact ⟨i.val,n,i.isLt,w⟩

end Orbit


variable {α : G →* G} {U : Matrix D D K}

theorem Coefficients.translated (a : Coefficients L ρ)
    (u : Intertwines (L.comp α) L U) (n : ℕ) :
    Coefficients L (ρ.comp (Pencil.power α n)) := by
  obtain ⟨q,e⟩ := a
  let M := (u.iterate n).unit.unit
  refine ⟨q.comp ((LinearMap.mulRight K (↑M⁻¹ : Matrix D D K)).comp
    (LinearMap.mulLeft K M.val)),fun x => ?_⟩
  have w : M.val * L x = L (Pencil.power α n x) * M.val := (u.iterate n).commutes x
  change q (M.val * L x * (↑M⁻¹ : Matrix D D K)) = ρ (Pencil.power α n x)
  rw [w,mul_assoc,Units.mul_inv,mul_one,e]

theorem Coefficients.periodic [FiniteDimensional K V] (a : Coefficients L ρ)
    (s : ρ.IsIrreducible) (u : Intertwines (L.comp α) L U) (o : Surjective α) :
    ∃ n : ℕ, 0 < n ∧ ∃ T : End K V, IsUnit T ∧
      ∀ g, T * ρ g = ρ (Pencil.power α n g) * T := by
  let B : ℕ → Representation K G V := fun n => ρ.comp (Pencil.power α n)
  have i (n) : (B n).IsIrreducible := simple_comp s fun g => by
    obtain ⟨x,w⟩ := o.iterate n g
    exact ⟨x,(Pencil.power_iterate _ _ _).trans w⟩
  obtain ⟨j,n,b,T,t,m⟩ := Orbit.equal_pair B (a.translated u) i
  obtain ⟨v,rfl⟩ := t
  refine ⟨n-j,Nat.sub_pos_of_lt b,↑v⁻¹,(v⁻¹).isUnit,fun g => ?_⟩
  obtain ⟨x,rfl⟩ := o.iterate j g
  have l : v.val * ρ (Pencil.power α n x) = ρ (Pencil.power α j x) * v.val := m x
  rw [Pencil.power_iterate,Pencil.power_iterate] at l
  rw [Pencil.power_iterate,← iterate_add_apply,Nat.sub_add_cancel b.le]
  apply v.isUnit.mul_right_inj.mp
  rw [← mul_assoc,Units.mul_inv,one_mul,← mul_assoc,l,mul_assoc,Units.mul_inv,mul_one]
end CatLib.Frobenius.Deformation
