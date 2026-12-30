/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:47:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicLattice
public import CatLib.FusionCategory.Frobenius.EllCocycles

/-! # Reduction of the difference of a linear form

If a linear form is not invariant, scale it so that its differences
on the lattice are integral and one is a unit. For an action close
to the identity these differences define a nonzero additive
character after reduction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000
open Set

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
local notation "bV" => Module.finBasis ℂ V
local notation "vκ" => vectorPlace V κ
variable {B : Type} [Group B] [TopologicalSpace B] {D : Set B}
  {α : Representation ℂ B V} {f : Dual ℂ V} {e : V}

def defect (α : Representation ℂ B V) (f : Dual ℂ V) (g : B) : Dual ℂ V :=
  f.comp (α g) - f

omit [FiniteDimensional ℂ V] [TopologicalSpace B] in
theorem defect_apply (g : B) (v : V) : defect α f g v = f (α g v) - f v := rfl

def IntegralDefect (κ : ℂ ≃+* PadicAlgCl ℓ) (α : Representation ℂ B V)
    (f : Dual ℂ V) : Prop :=
  ∀ g i, ‖κ (defect α f g (bV i))‖ ≤ 1

theorem defect_cont (c : PlaceContinuous κ.toRingHom α) (f : Dual ℂ V) (v : V) :
    Continuous fun g => κ (defect α f g v) := by
  simp only [defect_apply,map_sub]
  exact ((c.apply (.const v)) f).sub continuous_const

theorem normalize_defect [CompactSpace B] (c : PlaceContinuous κ.toRingHom α)
    {a : B} {v : V} (h : f (α a v) ≠ f v) :
    ∃ (r : ℂ) (b : B) (e : V), IntegralDefect κ α (r • f) ∧ ‖vκ e‖ ≤ 1 ∧
      defect α (r • f) b e = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, defect α f a (bV i) ≠ 0 := by
    by_contra! q
    have z : defect α f a = 0 := (bV).ext fun j => q j
    exact sub_ne_zero.mpr h (show defect α f a v = 0 by rw [z,LinearMap.zero_apply])
  let F (u : B × Fin (finrank ℂ V)) := ‖κ (defect α f u.1 (bV u.2))‖
  have cc : Continuous F :=
    continuous_prod_of_discrete_right.mpr (fun i => (defect_cont c f (bV i)).norm)
  obtain ⟨⟨b,j⟩,_,bound⟩ := isCompact_univ.exists_isMaxOn (f := F)
    ⟨(a,i),mem_univ _⟩ cc.continuousOn
  let r := defect α f b (bV j)
  have p : 0 < ‖κ r‖ :=
    (norm_pos_iff.mpr ((map_ne_zero_iff _ κ.injective).mpr hi)).trans_le
      (bound (mem_univ (a,i)) : F (a,i) ≤ F (b,j))
  have eq (g : B) (w : V) : defect α (r⁻¹ • f) g w = r⁻¹ * defect α f g w := by
    simp only [defect_apply,LinearMap.smul_apply,smul_eq_mul,mul_sub]
  refine ⟨r⁻¹,b,bV j,?_,basis_bound (V := V) κ j,?_⟩
  · intro g k
    rw [eq,map_mul,map_inv₀,norm_mul,norm_inv,inv_mul_le_iff₀ p,mul_one]
    change F (g,k) ≤ F (b,j)
    exact bound (mem_univ (g,k))
  rw [eq]
  change r⁻¹ * r = 1
  exact inv_mul_cancel₀ (fun hr : r = 0 => by simp [hr] at p)

omit [TopologicalSpace B] in
theorem IntegralDefect.bound (u : IntegralDefect κ α f) (g : B)
    {v : V} (h : ‖vκ v‖ ≤ 1) : ‖κ (defect α f g v)‖ ≤ 1 := dual_bound (u g) h

omit [TopologicalSpace B] in
theorem IntegralDefect.small (u : IntegralDefect κ α f) (g : B)
    {v : V} (h : ‖vκ v‖ < 1) : ‖κ (defect α f g v)‖ < 1 := dual_small (u g) h

theorem IntegralDefect.reduce (u : IntegralDefect κ α f)
    (c : PlaceContinuous κ.toRingHom α) (triv : ∀ g ∈ D, α g = 1)
    (small : ∀ g, nearOne (matrixPlace V κ (α g))) (R : Reduction κ)
    (h : ‖vκ e‖ ≤ 1) :
    ∃ d : ModCharacter ℓ D, ∀ g, d.val g = R.val (defect α f g e) := by
  refine ⟨⟨_,R.lc (defect_cont c f e) (fun g => u.bound g h),?_,?_⟩,fun _ => rfl⟩
  · intro x y
    have k : defect α f (x*y) e - (defect α f x e + defect α f y e) =
        defect α f x (α y e - e) := by
      rw [map_sub]
      simp only [defect_apply,map_mul,Module.End.mul_apply]
      abel
    rw [← R.add (u.bound _ h) (u.bound _ h)]
    apply R.close
    · rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (u.bound _ h) (u.bound _ h))
    rw [k]
    exact u.small _ ((small y).move h)
  intro g hg
  rw [defect_apply,triv g hg,Module.End.one_apply,sub_self,R.zero]

theorem kills_other_primes (c : PlaceContinuous κ.toRingHom α)
    (small : ∀ g, nearOne (matrixPlace V κ (α g))) :
    ∀ g ∈ otherPrimes B ℓ, α g = 1 := by
  rintro g ⟨q,hq,ne,pr⟩
  let f := (Units.coeHom _).comp (adicMatrices κ α)
  have cf : Continuous f := adicMatrices.cont (κ := κ) c
  apply (matrixPlace V κ).injective
  rw [map_one]
  apply small_power_limit ((Nat.coprime_primes Fact.out hq).mpr ne) (small g)
  change Filter.Tendsto (fun n : ℕ => (f g)^(q^n)) Filter.atTop (nhds 1)
  simpa only [Function.comp_def,map_one,map_pow] using (cf.tendsto 1).comp pr

end CatLib.Frobenius.External.Companion
