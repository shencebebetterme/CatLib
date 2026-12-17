/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:58:14 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightAbelian
public import CatLib.HopfAlgebra.Quantum.WeightDual
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningSpanning
public import Mathlib.CategoryTheory.Simple

/-! # Cyclicity from graded simplicity

The image of the orbit map at a homogeneous vector is closed under all
integral weight projections. Restriction of the projectors makes this image
a graded subobject, so it fills a simple object whenever the vector is nonzero.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open CategoryTheory Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe u
variable {k ι : Type u} [Field k] {D : Datum k ι}

/-- A subspace stable under both the action and the integral weight projections. -/
structure GradedSubmodule (X : WeightModule D) where
  space : Submodule k X.obj.V
  action : ∀ r x, x ∈ space → X.obj.ρ r x ∈ space
  graded : ∀ a x, x ∈ space → X.p.proj a x ∈ space

namespace GradedSubmodule
variable {X : WeightModule D} (S : GradedSubmodule X)

/-- Restrict the quantum-group action to the stable subspace. -/
def rep : FiniteModuleRep k (Specialized D) where
  V := ModuleCat.of k S.space
  finite := inferInstanceAs (FiniteDimensional k S.space)
  ρ := {
    toFun r := (X.obj.ρ r).restrict (S.action r)
    map_one' := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_one X.obj.ρ) x.val)
    map_mul' r t := LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun (map_mul X.obj.ρ r t) x.val)
    map_add' r t := LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun (map_add X.obj.ρ r t) x.val)
    map_zero' := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_zero X.obj.ρ) x.val)
    commutes' c := LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun (X.obj.ρ.commutes c) x.val) }

/-- Every integral weight space in the submodule inherits its projector. -/
def projectors : WeightProjectors D S.rep where
  proj a := (X.p.proj a).restrict (S.graded a)
  orth a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have e := LinearMap.congr_fun (X.p.projectors.orth a b) x.val
    split <;> split at e
    · exact e
    · contradiction
    · contradiction
    · exact e
  total := by
    obtain ⟨t, ht, he⟩ := X.p.projectors.total
    refine ⟨t, fun a ha => LinearMap.ext fun x => Subtype.ext
      (LinearMap.congr_fun (ht a ha) x.val), ?_⟩
    apply LinearMap.ext
    intro x
    change (∑ a ∈ t, (X.p.proj a).restrict (S.graded a) : Module.End k S.space)
      (show S.space from x) = x
    rw [LinearMap.sum_apply]
    apply Subtype.ext
    change (S.space.subtype (∑ a ∈ t, (X.p.proj a).restrict (S.graded a) x)) = x.val
    rw [map_sum]
    have e := LinearMap.congr_fun he x.val
    rw [LinearMap.sum_apply] at e
    exact e
  toral a i := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (X.p.projectors.toral a i) x.val)
  shift a s i n := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (X.p.projectors.shift a s i n) x.val)

/-- The induced graded representation. -/
def toWeightModule : WeightModule D := ⟨S.rep, _, S.projectors.toBasis⟩

/-- The inclusion intertwines the action and the integral grading. -/
def inclusion : S.toWeightModule ⟶ X :=
  let f : S.rep ⟶ X.obj := ⟨ModuleCat.ofHom S.space.subtype, fun _ _ => rfl⟩
  ⟨f, out_comm S.projectors (Y := X) f (fun _ => rfl)⟩

instance : Mono S.inclusion where
  right_cancellation {Z} f g h := by
    apply hom_ext
    apply FiniteModuleRep.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact Subtype.ext (congrArg (fun l : Z ⟶ X => l.val.hom.hom z) h)

/-- A nonzero graded submodule of a simple object is the entire space. -/
theorem eq_top [Simple X] {x : X.obj.V} (hx : x ∈ S.space) (hne : x ≠ 0) :
    S.space = ⊤ := by
  have hn : S.inclusion ≠ 0 := by
    intro h
    let v : S.toWeightModule.obj.V := (⟨x,hx⟩ : S.space)
    exact hne (congrArg (fun l : S.toWeightModule ⟶ X => l.val.hom.hom v) h)
  let := isIso_of_mono_of_nonzero hn
  apply top_unique
  intro y _
  let z : S.space := (inv S.inclusion).val.hom.hom y
  have e : z.val = y := congrArg (fun l : X ⟶ X => l.val.hom.hom y)
    (IsIso.inv_hom_id S.inclusion)
  exact e ▸ z.property

end GradedSubmodule

variable (X : WeightModule D)

/-- A projection passes through a divided power by subtracting its displacement. -/
theorem proj_dp (a : ι → ℤ) (s : Half) (i : ι) (n : ℕ) (v : X.obj.V) :
    X.p.proj a (X.obj.ρ (dp D s i n) v) =
      X.obj.ρ (dp D s i n) (X.p.proj (a - displacement D s i n) v) := by
  suffices e : X.p.proj a * X.obj.ρ (dp D s i n) =
      X.obj.ρ (dp D s i n) * X.p.proj (a - displacement D s i n) from LinearMap.congr_fun e v
  apply X.p.basis.ext
  intro b
  rw [Module.End.mul_apply, Module.End.mul_apply, WeightBasis.proj_basis]
  apply X.p.basis.ext_elem
  intro d
  rw [WeightBasis.proj_repr]
  by_cases h : X.p.basis.repr (X.obj.ρ (dp D s i n) (X.p.basis b)) d = 0
  · split <;> split <;> simp_all only [map_zero, Finsupp.zero_apply]
  · rw [X.p.shift s i n b d h, eq_sub_iff_add_eq]
    split <;> simp only [map_zero, Finsupp.zero_apply]

private theorem proj_diagonal (a : ι → ℤ) (r : Specialized D)
    (h : ∀ b, ∃ c : k, X.obj.ρ r (X.p.basis b) = c • X.p.basis b) (v : X.obj.V) :
    X.p.proj a (X.obj.ρ r v) = X.obj.ρ r (X.p.proj a v) := by
  suffices e : X.p.proj a * X.obj.ρ r = X.obj.ρ r * X.p.proj a from LinearMap.congr_fun e v
  apply X.p.basis.ext
  intro b
  obtain ⟨c,hc⟩ := h b
  rw [Module.End.mul_apply, Module.End.mul_apply, hc, map_smul, WeightBasis.proj_basis]
  split <;> simp [hc]

/-- The component from degree `a` to degree `b` is represented by one element
of the algebra simultaneously on every integrally graded representation. -/
theorem proj_orbit_uniform (D : Datum k ι) (a : ι → ℤ) (r : Specialized D) (b : ι → ℤ) :
    ∃ t : Specialized D, ∀ (X : WeightModule D) (x : X.obj.V),
      X.p.proj a x = x → X.p.proj b (X.obj.ρ r x) = X.obj.ρ t x := by
  induction r using generator_induction D generalizing b with
  | one =>
    refine ⟨if a = b then 1 else 0, ?_⟩
    intro X x hx
    rw [map_one, Module.End.one_apply]
    have e := X.p.projectors.apply_of_mem (b := a) (x := x) ⟨x,hx⟩ b
    change X.p.proj b x = _ at e
    rw [e]
    split <;> simp
  | smul c r hr =>
    obtain ⟨t,ht⟩ := hr b
    refine ⟨c • t, ?_⟩
    intro X x hx
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ht X x hx]
  | add r s hr hs =>
    obtain ⟨t,ht⟩ := hr b
    obtain ⟨u,hu⟩ := hs b
    refine ⟨t+u, ?_⟩
    intro X x hx
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      map_add, ht X x hx, hu X x hx]
  | gen s i n r hr =>
    obtain ⟨t,ht⟩ := hr (b - displacement D s i n)
    refine ⟨dp D s i n * t, ?_⟩
    intro X x hx
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, proj_dp, ht X x hx]
  | tor i r hr =>
    obtain ⟨t,ht⟩ := hr b
    refine ⟨specialize D (torus D i) * t, ?_⟩
    intro X x hx
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      proj_diagonal X b _ (fun j => ⟨_, X.p.toral j i⟩), ht X x hx]
  | inv i r hr =>
    obtain ⟨t,ht⟩ := hr b
    refine ⟨specialize D (torusInv D i) * t, ?_⟩
    intro X x hx
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      proj_diagonal X b _ (fun j => ⟨_, (X.p.toral j).torusInv_apply i⟩), ht X x hx]

variable {a : ι → ℤ} {x : X.obj.V}

/-- Projecting an orbit of a homogeneous vector never leaves that orbit. -/
theorem proj_orbit (hx : X.p.proj a x = x) (r : Specialized D) (b : ι → ℤ) :
    ∃ t : Specialized D, X.obj.ρ t x = X.p.proj b (X.obj.ρ r x) := by
  obtain ⟨t, ht⟩ := proj_orbit_uniform D a r b
  exact ⟨t, (ht X x hx).symm⟩

/-- The cyclic subrepresentation generated by a homogeneous vector. -/
def orbit (hx : X.p.proj a x = x) : GradedSubmodule X where
  space := LinearMap.range (X.obj.eval x)
  action r y hy := by
    obtain ⟨t,rfl⟩ := hy
    exact ⟨r*t, by rw [FiniteModuleRep.eval_apply, map_mul]; rfl⟩
  graded b y hy := by
    obtain ⟨r,rfl⟩ := hy
    exact X.proj_orbit hx r b

/-- Every nonzero homogeneous vector of a graded simple module is cyclic. -/
theorem cyclic [Simple X] (hx : X.p.proj a x = x) (hne : x ≠ 0) (y : X.obj.V) :
    ∃ r : Specialized D, X.obj.ρ r x = y := by
  have h : x ∈ (X.orbit hx).space := ⟨1, by simp⟩
  have hy : y ∈ (X.orbit hx).space := by rw [(X.orbit hx).eq_top h hne]; trivial
  exact hy

end CatLib.QuantumGroup.Lusztig.WeightModule
