/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:37:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SummandModel

/-! # Active strands and neighboring twists

In prime rank, without finite orbits of lines, every active strand
has an irreducible motion subgroup on the ordered cover. Consecutive
two-strand twists must then fail to commute.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Motion
open ArtinBraid ColoredBraid OrderedCover RankOneUpdate Module Profile
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

local notation "σ" => ordered ρ
local notation "F" => Fin (n+1)
local notation "T" => chord w

def SimpleMotions : Prop :=
  ∀ p q : Fin (n+1), q.val = p.val+1 →
    Representation.IsIrreducible ((ordered ρ).comp (moving w p q).subtype)

theorem witness (active : Active ρ n) {p q : F} (e : q.val = p.val+1) :
    ∃ t, ¬ Scalar (σ (step w p q t)) := by
  by_contra! h
  apply active p (by omega)
  intro t ht
  rw [← e,edge,edge,projective_eq]
  exact h ⟨t,by omega⟩

variable [FiniteDimensional ℂ V]

theorem simpleMotions_of_prime (active : Active ρ n) (irr : (ordered ρ).IsIrreducible)
    (prime : (finrank ℂ V).Prime) (inf : ¬ FiniteLineOrbit ρ) : SimpleMotions ρ := by
  intro p q e
  obtain ⟨t,ns⟩ := witness ρ active e
  have := normal w (gap_next e)
  exact normal_prime (σ) irr prime (fun a => inf (finite_line_of_kernel ρ (perm w) a))
    _ (member w t) ns

variable {ρ} (simple : SimpleMotions ρ)

include simple

theorem motion_central {p q : F} (e : q.val = p.val+1) (X : End ℂ V)
    (h : ∀ t, Commute (σ (step w p q t)) X) : Scalar X := by
  apply StrandDescent.Commuting.schur (simple p q e) X
  intro g
  have a : g.val ∈ Subgroup.closure (Set.range (step w p q)) := g.property
  change Commute (σ g.val) X
  generalize g.val = x at a ⊢
  induction a using Subgroup.closure_induction with
  | mem t ht => obtain ⟨i,rfl⟩ := ht; exact h i
  | one => rw [map_one]; exact Commute.one_left _
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_left hy
  | inv x _ hx =>
    change Commute (σ x⁻¹) X
    change σ x⁻¹ * X = X * σ x⁻¹
    calc
      _ = σ x⁻¹ * (X * σ x) * σ x⁻¹ := by
        rw [mul_assoc,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [← hx.eq,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

theorem short_nonscalar (active : Active ρ n) {x y z : F}
    (a : y.val = x.val+1) (b : z.val = y.val+1) : ¬ Scalar (σ (T x z)) := by
  intro scalar
  have cent : Hexagon.Central ((σ).toHomUnits (T x z)) := by
    intro u
    apply Units.ext
    obtain ⟨t,e⟩ := scalar
    exact (show Commute (σ (T x z)) u.val by rw [e]; exact (Commute.one_left _).smul_left _).eq
  obtain ⟨t,ns⟩ := witness ρ active b
  apply ns
  apply motion_central simple a
  intro i
  exact congrArg Units.val (adjacent (σ).toHomUnits (gap_next a) (gap_next b)
    (by omega) cent i t).eq

theorem neighbors (active : Active ρ n) {x y z u : F}
    (a : y.val = x.val+1) (b : z.val = y.val+1) (c : u.val = z.val+1) :
    ¬ Commute (σ (T x z)) (σ (T y u)) := by
  intro h
  apply short_nonscalar simple active a b
  apply motion_central simple c
  intro t
  have comm : Commute (σ (T x z)) (σ (step w z u t)) := by
    change Commute (((σ).toHomUnits (T x z)).val) (((σ).toHomUnits (step w z u t)).val)
    suffices Commute ((σ).toHomUnits (T x z)) ((σ).toHomUnits (step w z u t)) from
      congrArg Units.val this.eq
    rw [step,map_mul,map_inv]
    apply Commute.mul_right
    · exact (separated w (by unfold Apart; grind)).map _
    apply Commute.inv_right
    by_cases e : t = y
    · subst t; exact Units.ext h.eq
    exact (separated w (by unfold Apart; grind)).map _
  exact comm.symm

abbrev shortTwist (ρ : Representation ℂ (stabilizer w) V) (i : ℕ) := ρ (arc w i (i+2))

theorem short_chain (active : Active ρ n) {i : ℕ} (hi : i+3 ≤ n) :
    ¬ Commute (shortTwist ρ i) (shortTwist ρ (i+1)) :=
  neighbors simple active (x := ⟨i,by omega⟩) (y := ⟨i+1,by omega⟩)
    (z := ⟨i+2,by omega⟩) (u := ⟨i+3,by omega⟩) rfl rfl rfl

omit simple [FiniteDimensional ℂ V] in
theorem short_apart {i j : ℕ} (ij : i+2 ≤ j) (jn : j+2 ≤ n) :
    Commute (shortTwist ρ i) (shortTwist ρ j) := by
  simp only [shortTwist,arc,min_eq_left (Nat.le_add_right _ _),max_eq_right (Nat.le_add_right _ _)]
  exact (Hexagon.apart (MonoidHom.id (stabilizer w)) (Nat.le_add_right i 2) (by omega)
    (Nat.le_add_right j 2) jn (.inl ij)).map ρ

end CatLib.Frobenius.External.Motion
