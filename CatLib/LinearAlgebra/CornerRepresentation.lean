/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:31:58 +08:00
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Basis.Basic

/-! # Restriction of a representation to a corner

For an idempotent `p`, compression sends `f` to the restriction of `p * f`
to the range of `p`. On a nonzero corner of a simple module the compressed
action remains irreducible.
-/

@[expose] public section
noncomputable section
namespace CatLib.CornerRepresentation
open Module
set_option backward.isDefEq.respectTransparency false
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (p : End k V)

/-- Compression to the range of a linear map. -/
def compress : End k V →ₗ[k] End k (LinearMap.range p) where
  toFun f := p.rangeRestrict.comp (f.comp (LinearMap.range p).subtype)
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

@[simp] theorem compress_apply (f : End k V) (v : LinearMap.range p) :
    (compress p f v).val = p (f v.val) := rfl

theorem range_fixed (hp : p * p = p) (v : LinearMap.range p) : p v.val = v.val := by
  obtain ⟨_, x, rfl⟩ := v
  exact LinearMap.congr_fun hp x

theorem nontrivial_range (hp : p ≠ 0) : Nontrivial (LinearMap.range p) := by
  obtain ⟨x, hx⟩ : ∃ x, p x ≠ 0 := by
    by_contra! h
    exact hp (LinearMap.ext h)
  exact ⟨p.rangeRestrict x, 0, fun h => hx (congrArg Subtype.val h)⟩

theorem compress_one (hp : p * p = p) : compress p 1 = 1 :=
  LinearMap.ext fun v => Subtype.ext (range_fixed p hp v)

theorem compress_self (hp : p * p = p) : compress p p = 1 := by
  ext v
  change p (p v.val) = v.val
  rw [range_fixed p hp, range_fixed p hp]

theorem compress_mul {f : End k V} (hf : f * p = f) (g : End k V) :
    compress p (f * g) = compress p f * compress p g := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact congrArg p (LinearMap.congr_fun hf.symm (g v.val))

theorem compress_zero_of_left {f : End k V} (hf : p * f = 0) : compress p f = 0 :=
  LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hf v.val)

theorem compress_zero_of_right {f : End k V} (hf : f * p = 0) : compress p f = 0 := by
  apply LinearMap.ext
  rintro ⟨_, x, rfl⟩
  exact Subtype.ext ((congrArg p (LinearMap.congr_fun hf x)).trans (map_zero p))

/-- The trace of an operator supported on the corner is unchanged by
compression, by cyclicity for rectangular products. -/
theorem trace_compress [FiniteDimensional k V] {f : End k V} (hf : f * p = f) :
    LinearMap.trace k _ (compress p f) = LinearMap.trace k V f := by
  refine (LinearMap.trace_comp_comm' (f.comp (LinearMap.range p).subtype) p.rangeRestrict).trans ?_
  exact congrArg (LinearMap.trace k V) hf

variable {R I : Type*} [Ring R] [Fintype I] (b : Basis I ℤ R) (ρ : R →+* End k V)

include b in
/-- To test invariance under a compressed action it suffices to test
the images of the integral basis. -/
theorem mem_of_basis (W : Submodule k (LinearMap.range p))
    (h : ∀ i v, v ∈ W → compress p (ρ (b i)) v ∈ W) (x : R)
    (v : LinearMap.range p) (hv : v ∈ W) : compress p (ρ x) v ∈ W := by
  rw [← b.sum_repr x, map_sum, map_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [map_zsmul, map_zsmul, LinearMap.smul_apply]
  exact W.toAddSubgroup.zsmul_mem (h i v hv) _

include b in
/-- Irreducibility passes to a corner. Pull a subspace back to all
vectors whose entire orbit projects into it. -/
theorem irreducible (hp : p * p = p)
    (irr : ∀ L : Submodule k V, (∀ i v, v ∈ L → ρ (b i) v ∈ L) → L = ⊥ ∨ L = ⊤)
    (W : Submodule k (LinearMap.range p))
    (h : ∀ i v, v ∈ W → compress p (ρ (b i)) v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let L : Submodule k V := {
    carrier := {v | ∀ x, p.rangeRestrict (ρ x v) ∈ W}
    zero_mem' := by intro x; simp
    add_mem' := by intro v w hv hw x; simp only [map_add]; exact W.add_mem (hv x) (hw x)
    smul_mem' := by intro r v hv x; simp only [map_smul]; exact W.smul_mem r (hv x) }
  have stable (i : I) (v : V) (hv : v ∈ L) : ρ (b i) v ∈ L := by
    intro x
    simpa only [map_mul, End.mul_apply] using hv (x * b i)
  rcases irr L stable with bot | top
  · left
    apply eq_bot_iff.mpr
    intro v hv
    have a : v.val ∈ L := fun x => mem_of_basis p b ρ W h x v hv
    rw [bot, Submodule.mem_bot] at a
    rw [Submodule.mem_bot]
    exact Subtype.ext a
  · right
    apply eq_top_iff.mpr
    intro v _
    have a : v.val ∈ L := top.ge trivial
    have hw := a 1
    rw [map_one, End.one_apply, show p.rangeRestrict v.val = v from
      Subtype.ext (range_fixed p hp v)] at hw
    exact hw

end CatLib.CornerRepresentation
