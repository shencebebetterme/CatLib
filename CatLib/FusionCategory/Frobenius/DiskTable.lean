/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:49:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskAttachment

/-! # One choice of disk coordinates per ordered list of contents -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)

open Dilation
variable {I : Type} [Fintype I] (F : I → C)


open groupCohomology Boundary Sphere

variable (t : BraidingTwist C) (c : I → ℕ)
    {r : ℕ} {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V)

/-- Index the attachment by its four actual quotient pieces. -/
inductive Entry (f : Ordered r 4 →* G) : Index I → Index I → Index I → Index I → Type where
  | ofAttachment (L : Attachment F t c σ f) :
      Entry f (idx L.a) (idx L.b) (idx L.d) (idx L.e)

namespace Entry
variable {F t c σ} {f : Ordered r 4 →* G} {a b d e : Index I}
    (L : Entry F t c σ f a b d e) (hr : 0 < r)
    (N : Four.Normalization (pull (Rep.of σ.dual) f)) (b' : cocycles₁ (Rep.of σ.dual))

def value : Module.Dual ℂ (𝟙_ C ⟶ objectFour F a b d e) :=
  match L with
  | .ofAttachment x => x.value hr N b'

local notation "col" => Hochschild.pair
theorem separate (ss : (pull (Rep.of σ.dual) f).ρ.IsSemisimpleRepresentation)
    (v : 𝟙_ C ⟶ part F a) (w : 𝟙_ C ⟶ part F b)
    (y : 𝟙_ C ⟶ part F d) (z : 𝟙_ C ⟶ part F e) :
    L.value hr N b' (col (col (col v w) y) z) = 0 := by
  cases L with
  | ofAttachment x => exact x.separate hr N b' ss v w y z

theorem onDisks (u : FieldFour F) (hu : u a b d e = L.value hr N b') :
    OnDisks F t c σ f b' u := by
  cases L with
  | ofAttachment x =>
    refine ⟨_,_,_,_,x.a,x.b,x.d,x.e,x.z,x.degree,x.left,x.right,N,fun v => ?_⟩
    rw [hu]
    exact x.value_eq hr N b' v

end Entry

def Active (a b d e : Index I) : Prop :=
  0 < a.1 ∧ 0 < b.1 ∧ 0 < d.1 ∧ 0 < e.1 ∧
  c = a.2.val + b.2.val + d.2.val + e.2.val

variable (D : Clutching (Ordered r)) {n : ℕ} (base : Ordered r n →* G)

/-- One slice per nonempty ordered partition. The other paths to a
slice may change by conjugation in the colored group. -/
structure Table where
  path : ∀ a b d e, Active c a b d e → (Ordered r 4 →* G)
  slice : ∀ a b d e h, Slice D base (path a b d e h)
  data : ∀ a b d e h, Entry F t c σ (path a b d e h) a b d e
  cover : ∀ k : Ordered r 4 →* G, Slice D base k →
    ∃ a b d e h, ∃ g : G, ∀ x, g * path a b d e h x = k x * g

namespace Table
variable {F t c σ D base} (L : Table F t c σ D base) (hr : 0 < r)

abbrev Choices := ∀ a b d e h, Four.Normalization (pull (Rep.of σ.dual) (L.path a b d e h))

variable (N : L.Choices) (b' : cocycles₁ (Rep.of σ.dual))

def values : FieldFour F := fun a b d e =>
  if h : Active c a b d e then (L.data a b d e h).value hr (N a b d e h) b' else 0

theorem onDisks (a b d e : Index I) (h : Active c a b d e) :
    OnDisks F t c σ (L.path a b d e h) b' (L.values hr N b') :=
  (L.data a b d e h).onDisks hr (N a b d e h) b' _ (dite_eq_left h)

variable [FiniteDimensional ℂ V] (det : Detects D base (Rep.of σ.dual))
    (ss : (pull (Rep.of σ.dual) base).ρ.IsSemisimpleRepresentation)

include det ss in
theorem choices : Nonempty L.Choices := by
  let : FiniteDimensional ℂ (Rep.of σ.dual) := inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ V))
  refine ⟨fun a b d e h => ?_⟩
  let : FiniteDimensional ℂ (pull (Rep.of σ.dual) (L.path a b d e h)) :=
    inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ V))
  exact Classical.choice (Four.normalization _ (det.slice_semisimple ss (L.slice a b d e h)))

include det ss in
theorem separate : SeparateZero F (L.values hr N b') := by
  let : FiniteDimensional ℂ (Rep.of σ.dual) := inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ V))
  intro a b d e v w y z
  unfold values
  split
  · next h =>
    exact (L.data a b d e h).separate hr (N a b d e h) b'
      (det.slice_semisimple ss (L.slice a b d e h)) v w y z
  · rfl

end Table
end CatLib.Frobenius.Disk
