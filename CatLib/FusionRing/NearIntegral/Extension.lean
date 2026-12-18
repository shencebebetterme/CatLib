/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:27:15 +08:00
-/
module

public import CatLib.FusionRing.NearIntegral.Subring

/-! # Extension by zero in Dong–Schopieray, Proposition 3.4 -/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData.IsNearIntegralAt
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An irreducible complex action of a ring. Only invariance under the
ring action is tested, since the subspaces are complex from the start. -/
def Irreducible {R : Type*} [Ring R] (f : R →+* Module.End ℂ V) : Prop :=
  Nontrivial V ∧ ∀ U : Submodule ℂ V, (∀ x v, v ∈ U → f x v ∈ U) → U = ⊥ ∨ U = ⊤


variable {I A : Type*} [Fintype I] [Ring A] {B : BasedRingData I A} {ρ : I}
    (h : B.IsNearIntegralAt ρ) (hu : B.IsUnital)
local notation "b" => B.basis

variable (f : h.complement hu →+* Module.End ℂ V)

/-- The representation does not act by the Perron character. -/
def NonPerron : Prop :=
  ∃ i, i ≠ ρ ∧ f (h.project hu (b i)) ≠ (B.fpDim (b i) : ℂ) • (1 : Module.End ℂ V)

theorem regularPart_action {i : I} (hi : i ≠ ρ) :
    f (h.project hu (b i)) * f (h.regularPart hu) =
    (B.fpDim (b i) : ℂ) • f (h.regularPart hu) := by
  have d : (B.coeff i ρ ρ : ℝ) = B.fpDim (b i) := h.integral_left hu hi
  rw [← map_mul,h.regularPart_left hu hi,map_zsmul,← d]
  simp only [Complex.ofReal_intCast,Int.cast_smul_eq_zsmul]

/-- The image of the regular element is an invariant subspace on which
the action is scalar. -/
theorem regularPart_zero (irr : Irreducible f) (np : h.NonPerron hu f) :
    f (h.regularPart hu) = 0 := by
  let T := f (h.regularPart hu)
  have inv (x : h.complement hu) (v : V) (hv : v ∈ LinearMap.range T) :
      f x v ∈ LinearMap.range T := by
    obtain ⟨w,rfl⟩ := hv
    have p (i : I) : f (h.project hu (b i)) (T w) ∈ LinearMap.range T := by
      by_cases hi : i = ρ
      · subst i; simp
      change (f (h.project hu (b i)) * f (h.regularPart hu)) w ∈ _
      rw [h.regularPart_action hu f hi]
      exact (LinearMap.range T).smul_mem _ (LinearMap.mem_range_self T w)
    have e : h.project hu (∑ i, (b).repr (x : A) i • b i) = x := by
      rw [Module.Basis.sum_repr,project_coe]
    rw [← e]
    simp only [map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun i _ => (LinearMap.range T).smul_of_tower_mem _ (p i)
  rcases irr.2 (LinearMap.range T) inv with bot | top
  · exact LinearMap.range_eq_bot.mp bot
  obtain ⟨i,hi,e⟩ := np
  exfalso
  apply e
  ext v
  obtain ⟨w,rfl⟩ := LinearMap.range_eq_top.mp top v
  exact DFunLike.congr_fun (h.regularPart_action hu f hi) w

/-- An additive projection followed by a representation is multiplicative
precisely when the regular part of the square is annihilated. -/
def extend (zero : f (h.regularPart hu) = 0) : A →+* Module.End ℂ V where
  __ := f.toAddMonoidHom.comp (h.project hu)
  map_one' := by
    change f (h.project hu ((1 : h.complement hu) : A)) = _
    rw [project_coe,map_one]
  map_mul' := by
    apply B.map_mul_of_basis
    intro i j
    change f (h.project hu (b i * b j)) = f (h.project hu (b i)) * f (h.project hu (b j))
    by_cases hi : i = ρ
    · subst i
      by_cases hj : j = ρ
      · subst j
        rw [project_exceptional,map_zero,mul_zero]
        exact zero
      rw [h.exceptional_mul hj,map_zsmul,project_exceptional,smul_zero,map_zero,zero_mul]
    by_cases hj : j = ρ
    · subst j
      rw [h.mul_exceptional hi,map_zsmul,project_exceptional,smul_zero,map_zero,mul_zero]
    rw [h.project_mul hu hi hj,map_mul]

theorem extend_unique (g : A →+* Module.End ℂ V) (r : ∀ x : h.complement hu, g x = f x)
    (z : g (b ρ) = 0) (x : A) : g x = f (h.project hu x) := by
  rw [← r,coe_project,map_sub,map_zsmul,z,smul_zero,sub_zero]

/-- Existence and uniqueness on the same representation space, without
any dimension bound on that space. -/
theorem extension (irr : Irreducible f) (np : h.NonPerron hu f) :
    ∃! g : A →+* Module.End ℂ V,
      Irreducible g ∧ (∀ x : h.complement hu, g x = f x) ∧ g (b ρ) = 0 := by
  let g := h.extend hu f (h.regularPart_zero hu f irr np)
  have r (x : h.complement hu) : g x = f x := congrArg f (h.project_coe hu x)
  refine ⟨g,⟨⟨irr.1,fun U i => irr.2 U (fun x v hv => by rw [← r]; exact i _ v hv)⟩,r,?_⟩,?_⟩
  · change f (h.project hu (b ρ)) = 0
    rw [project_exceptional,map_zero]
  · rintro g' ⟨_,r',z⟩
    exact RingHom.ext (h.extend_unique hu f g' r' z)

end CatLib.BasedRingData.IsNearIntegralAt
