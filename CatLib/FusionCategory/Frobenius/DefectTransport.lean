/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:46:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BasisPair

/-! # Invariance of the two-filtration defect under an isometry -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BasisPair.Restricts
open Module
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    {v : AbsoluteValue k ℝ} (hv : IsNonarchimedean v)
    {b : BasisPair k V} {d : BasisPair k W} {i : V →ₗ[k] W}
    (h : d.Restricts v b i) (hi : Function.Injective i)

include h hi

theorem restricted (A : Submodule k V) :
    restrictedChange v hv b.fst b.snd A =
      restrictedChange v hv d.fst d.snd (A.map i) := by
  have hr := b.restrict_sub v hv A
  have he : d.Restricts v (b.sub v hv A) (i.comp A.subtype) :=
    ⟨fun x => (hr.1 x).trans (h.1 _), fun x => (hr.2 x).trans (h.2 _)⟩
  have hA : LinearMap.range (i.comp A.subtype) = A.map i := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨y, y.property, hy⟩, fun ⟨y, hy, e⟩ => ⟨⟨y, hy⟩, e⟩⟩
  have eq := he.cost_eq hv 0 (hi.comp A.subtype_injective) hA
  simp only [part, cost, zero_mul, sub_zero] at eq
  exact eq

variable {A B : Submodule k V} {A' B' : Submodule k W}

omit [Module.Finite k V] [Module.Finite k W] in
theorem pull_split (ha : A.map i = A') (hb : B.map i = B') (hs : SplitsSum v d.snd A' B') :
    SplitsSum v b.snd A B := by
  subst A' B'
  intro z
  have hz : i z.val ∈ A.map i ⊔ B.map i := by
    rw [← Submodule.map_sup]
    exact ⟨_,z.property,rfl⟩
  obtain ⟨⟨x,y⟩,he,hle⟩ := hs ⟨_,hz⟩
  obtain ⟨a,ha,ea⟩ := x.property
  obtain ⟨u,hu,eu⟩ := y.property
  refine ⟨(⟨a,ha⟩,⟨u,hu⟩), Subtype.ext (hi ?_), ?_⟩
  · change i (a + u) = _
    rw [map_add, ea, eu]
    exact congrArg Subtype.val he
  · change max (coordSupNorm v b.snd a) (coordSupNorm v b.snd u) ≤ _
    rw [h.2, h.2, h.2, ea, eu]
    exact hle

theorem defect (ha : A.map i = A') (hb : B.map i = B') (hs : SplitsSum v d.snd A' B') :
    (FiltrationSquare.ofSubmodules v hv b.fst b.snd A B (h.pull_split hi ha hb hs)).theta =
      (FiltrationSquare.ofSubmodules v hv d.fst d.snd A' B' hs).theta := by
  change restrictedChange _ _ _ _ _ + restrictedChange _ _ _ _ _ -
    restrictedChange _ _ _ _ _ - restrictedChange _ _ _ _ _ = _
  rw [h.restricted hv hi, h.restricted hv hi, h.restricted hv hi, h.restricted hv hi,
    Submodule.map_sup, Submodule.map_inf i hi, ha, hb]
  rfl

end CatLib.Frobenius.BasisPair.Restricts
