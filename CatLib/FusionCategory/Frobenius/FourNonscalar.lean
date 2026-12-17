/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:41:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimplePentagon

/-! # Four strands in rank three without scalar proper intervals -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals RankOneUpdate
  Constituent OrderedCover Hexagon
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)

/-- A scalar twist of an interval containing at least two strands
and strictly fewer than the full number of strands. -/
def ProperScalar : Prop :=
  ∃ i j : ℕ, i+2 ≤ j ∧ j ≤ n ∧ j-i < n ∧ Scalar (ρ (Hexagon.loop w i j))

omit [FiniteDimensional ℂ V] in
theorem ordered_simple (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) (L : Submodule ℂ V)
    (h : ∀ g ∈ intervalGenerators w, Keeps (ρ g) L) : L = ⊥ ∨ L = ⊤ := by
  let P : Subrepresentation (ordered ρ) := {
    toSubmodule := L
    apply_mem_toSubmodule := fun g => stable_closure ρ (L.restrictScalars ℤ)
      (s := intervalGenerators w) h (fun x hx => q x (intervalGenerators_twist w hx))
      g.val ((intervalGenerators_kernel w).le g.property) }
  exact (eq_bot_or_eq_top P).imp (fun e => congrArg Subrepresentation.toSubmodule e)
    (fun e => congrArg Subrepresentation.toSubmodule e)

theorem scalar_of_interval_central [Nontrivial V] (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (X : End ℂ V) (h : ∀ g ∈ intervalGenerators w, Commute (ρ g) X) : Scalar X := by
  obtain ⟨a,ha⟩ := End.exists_eigenvalue X
  have e := (ordered_simple ρ irr q (X.eigenspace a) (fun g hg => keeps_eigen (h g hg) a)).resolve_left ha
  exact ⟨a,LinearMap.ext fun v => End.mem_eigenspace_iff.mp
    (show v ∈ X.eigenspace a by rw [e]; trivial)⟩

namespace FourStrands

variable {u : Fin 4 → I} (σ : Representation ℂ (stabilizer u) V)
local notation "T" => (fun i j => σ (Hexagon.loop u i j))

theorem cases_interval [Nontrivial V] (irr : (ordered σ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer u), QuasiUnipotent σ g) (x : stabilizer u)
    (hx : x ∈ intervalGenerators u) :
    Scalar (σ x) ∨ σ x = T 0 2 ∨ σ x = T 1 3 ∨ σ x = T 2 4 ∨ σ x = T 0 3 ∨ σ x = T 1 4 := by
  obtain ⟨i,l,h,e⟩ := hx
  by_cases small : l ≤ 1
  · have t : x = 1 := by
      apply Subtype.ext
      rw [← e]
      rcases (by omega : l = 0 ∨ l = 1) with rfl|rfl
      · rfl
      rw [twist_one]; rfl
    exact .inl ⟨1,by rw [t,map_one,one_smul]⟩
  by_cases all : l = 4
  · left
    apply scalar_of_interval_central σ irr q
    rintro y ⟨j,m,le,f⟩
    apply Commute.map
    apply Subtype.ext
    rw [Subgroup.coe_mul,Subgroup.coe_mul,← e,← f]
    exact (nested (strand_artin 4) _ _ _ _ h (by omega) (by omega)).symm.eq
  have a : x = Hexagon.loop u i (i+l) := by
    apply Subtype.ext
    rw [loop_val (by omega) h,Nat.add_sub_cancel_left,e]
  right
  rw [a]
  rcases (by omega : l = 2 ∨ l = 3) with rfl|rfl
  · have : i ≤ 2 := by omega
    interval_cases i <;> simp
  have : i ≤ 1 := by omega
  interval_cases i <;> simp

theorem five [Nontrivial V] (irr : (ordered σ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer u), QuasiUnipotent σ g) :
    SimpleFive (T 0 2) (T 1 3) (T 2 4) (T 0 3) (T 1 4) := by
  have h := Hexagon.five σ.toHomUnits (i := 0) (j := 1) (k := 2) (l := 3) (m := 4)
    (by decide) (by decide) (by decide) (by decide) le_rfl
  refine ⟨congrArg Units.val h.ac.eq,congrArg Units.val h.db.symm.eq,
    ?_,?_,congrArg Units.val h.be.symm.eq,?_⟩
  · exact congrArg Units.val (apart σ.toHomUnits (i := 1) (j := 4) (k := 2) (l := 4)
      (by decide) le_rfl (by decide) le_rfl (by decide)).symm.eq
  · exact congrArg Units.val (apart σ.toHomUnits (i := 0) (j := 3) (k := 0) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)).eq
  intro L a b c d e
  apply ordered_simple σ irr q
  intro g hg
  rcases cases_interval σ irr q g hg with ⟨z,hz⟩|t|t|t|t|t
  · rw [hz]
    exact fun v hv => L.smul_mem z hv
  all_goals rwa [t]

theorem reflections (irr : (ordered σ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer u), QuasiUnipotent σ g)
    (dim : finrank ℂ V = 3) (ns : ¬ ProperScalar σ) : IntervalReflections σ := by
  have := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
  have h := five σ irr q
  have r (i j : ℕ) (a : i ≤ j) (b : j ≤ 4) : Reflection.cyclotomic (T i j) :=
    Reflection.quasi_cyclotomic σ (q _ (intervalGenerators_twist u (loop_mem a b)))
  have s (i j : ℕ) (a : i+2 ≤ j) (b : j ≤ 4) (c : j-i < 4) : ¬ Scalar (T i j) :=
    fun t => ns ⟨i,j,a,b,c,t⟩
  intro x hx
  rcases cases_interval σ irr q x hx with ⟨z,hz⟩|t|t|t|t|t
  · have cycl := Reflection.quasi_cyclotomic σ (q x (intervalGenerators_twist u hx))
    obtain ⟨v,nv⟩ := exists_ne (0 : V)
    obtain ⟨m,hm,e⟩ := (cycl z v nv (by rw [hz]; rfl)).exists_pow_eq_one
    exact ⟨z,m,0,0,hm,e,by simp [hz]⟩
  all_goals rw [t]
  all_goals first | apply h.first dim | apply h.rot.first dim | apply h.rot.rot.first dim |
    apply h.rot.rot.rot.first dim | apply h.rot.rot.rot.rot.first dim
  all_goals first | apply r <;> decide | apply s <;> decide

end FourStrands

theorem integralModel_four_nonscalar (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (dim : finrank ℂ V = 3) (count : n = 4) (ns : ¬ ProperScalar ρ) : IntegralModel ρ := by
  subst n
  by_cases simple : (ordered ρ).IsIrreducible
  · exact integralModel_rank_three_reflections ρ irr q (FourStrands.reflections ρ simple q dim ns) dim.le
  exact integralModel_of_reducible ρ irr q simple (.inl (by omega))

end CatLib.Frobenius.External
