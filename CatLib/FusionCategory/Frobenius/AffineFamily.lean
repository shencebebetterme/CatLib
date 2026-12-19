/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:55:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineIrreducible
public import CatLib.FusionCategory.Frobenius.NormalCharacter

/-! # Joint affine support for independent cocycles on a normal subgroup -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.AffineImage
open Boundary groupCohomology TwistQuotient Module Constituent
open scoped Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {G ι : Type} [Group G] {B : Rep.{0} ℂ G}

def copies (B : Rep.{0} ℂ G) (ι : Type) : Rep.{0} ℂ G := Rep.of {
  toFun g := LinearMap.pi fun i : ι => (B.ρ g).comp (LinearMap.proj i : (ι → B) →ₗ[ℂ] B)
  map_one' := by
    ext u i
    change B.ρ 1 (u i) = u i
    rw [map_one,End.one_apply]
  map_mul' := by
    intro g h
    ext u i
    change B.ρ (g*h) (u i) = B.ρ g (B.ρ h (u i))
    rw [map_mul,End.mul_apply] }

def together (b : ι → cocycles₁ B) : cocycles₁ (copies B ι) :=
  ⟨fun g i => b i g,(mem_cocycles₁_iff _).mpr fun g h => by
    funext i
    exact (mem_cocycles₁_iff (b i)).mp (b i).property g h⟩

variable [Fintype ι]

theorem copies_ss (ss : B.ρ.IsSemisimpleRepresentation) :
    (copies B ι).ρ.IsSemisimpleRepresentation := by
  let R := (copies B ι).ρ
  have : IsSemisimpleModule ℂ[G] B.ρ.asModule :=
    B.ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp ss
  let e : R.asModule ≃ₗ[ℂ[G]] (ι → B.ρ.asModule) := {
    toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := by
      intro a x
      change (fun i => (R.asModuleEquiv (a • x) : ι → B) i) =
        a • (show ι → B.ρ.asModule from x)
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [add_smul,add_smul,map_add]; exact congrArg₂ (· + ·) ha hb
      | single g t =>
        funext i
        rw [Pi.smul_apply,Representation.single_smul,Representation.single_smul]
        rfl }
  apply R.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mpr
  exact IsSemisimpleModule.congr e

variable [FiniteDimensional ℂ B] (irr : B.ρ.IsIrreducible)
    {W : Type} [AddCommGroup W] [Module ℂ W]

include irr

theorem test_coordinates (A : Subrepresentation (copies B ι).ρ) (f : ι → B →ₗ[ℂ] W)
    (ann : ∀ u : ι → B, u ∈ A.toSubmodule → ∑ i, f i (u i) = 0)
    (x : B) (φ : Dual ℂ W) (v : ι → B) (hv : v ∈ A.toSubmodule) :
    ∑ i, φ (f i x) • v i = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ψ
  let T := ψ.smulRight x
  have mem (Y : End ℂ B) (h : Y ∈ Submodule.span ℂ (Set.range B.ρ)) :
      (fun i => Y (v i)) ∈ A.toSubmodule := by
    induction h using Submodule.span_induction with
    | mem Y h => obtain ⟨g,rfl⟩ := h; exact A.apply_mem_toSubmodule g hv
    | zero => exact A.toSubmodule.zero_mem
    | add a b _ _ ha hb => exact A.toSubmodule.add_mem ha hb
    | smul a b _ hb => exact A.toSubmodule.smul_mem a hb
  have eq := congrArg φ (ann _ (mem T (by rw [full_operator_span _ irr]; trivial)))
  simp only [T,LinearMap.smulRight_apply,map_sum,map_smul,smul_eq_mul,map_zero] at eq
  simp only [map_sum,map_smul,smul_eq_mul]
  simpa only [mul_comm] using eq

/-- A family of cocycles independent after restriction cannot be
annihilated by any nonzero family of intertwining maps, even after
changing all their primitives separately. -/
theorem simultaneous (N : Subgroup G) [N.Normal] (b : ι → cocycles₁ B)
    (ind : ∀ (a : ι → ℂ) (v : B), N ≤ fixesNegative (∑ i, a i • b i) v → a = 0)
    (f : ι → B →ₗ[ℂ] W)
    (stable : ∀ (g : N) (v : ι → B), ∑ i, f i (v i) = 0 →
      ∑ i, f i (B.ρ g.val (v i)) = 0)
    (y : ι → B)
    (zero : ∀ g : N, ∑ i, f i (transform (b i) g.val (y i) - y i) = 0) :
    ∀ i, f i = 0 := by
  let F : (ι → B) →ₗ[ℂ] W := {
    toFun v := ∑ i, f i (v i)
    map_add' v u := by simp [Finset.sum_add_distrib]
    map_smul' t v := by simp [Finset.smul_sum] }
  let U : Subrepresentation (part (copies B ι) N) := {
    toSubmodule := LinearMap.ker F
    apply_mem_toSubmodule := fun g v hv => stable g v hv }
  let : FiniteDimensional ℂ (copies B ι) := inferInstanceAs (FiniteDimensional ℂ (ι → B))
  have ss := normal_restriction (copies B ι).ρ N (copies_ss (B := B) inferInstance)
  obtain ⟨A,le,z,hz⟩ := ambient_support (together b) N ss U ⟨y,zero⟩
  intro j
  ext x
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let a (i : ι) := φ (f i x)
  let v : ι → B := z
  suffices a = 0 from congrFun this j
  apply ind a (∑ i, a i • v i)
  intro g hg
  have h := test_coordinates irr A f (fun _ hu => le hu) x φ _ (hz ⟨g,hg⟩)
  change ∑ i, a i • (B.ρ g (v i) - b i g - v i) = 0 at h
  simp only [smul_sub,Finset.sum_sub_distrib,sub_eq_zero] at h
  let eval : cocycles₁ B →ₗ[ℂ] B := {
    toFun d := d g
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  change B.ρ g (∑ i, a i • v i) - ∑ i, a i • v i = eval (∑ i, a i • b i)
  simp only [map_sum,map_smul]
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))

end CatLib.Frobenius.External.AffineImage
