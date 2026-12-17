/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:35:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SubmoduleDefect
import all CatLib.NumberTheory.UltrametricDeterminant
import Mathlib.Tactic.Linarith

/-! # Determinant differences on inverse images under a quotient

Subtract a fixed multiple of the dimension so that comparisons with
a prescribed slope are additive. For a subspace in a quotient take
its inverse image and subtract the contribution of the kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

structure BasisPair (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  fst : Basis (Fin (finrank k V)) k V
  snd : Basis (Fin (finrank k V)) k V

namespace BasisPair
variable {k V W U : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U]
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) (l : ℝ)
    (b : BasisPair k V) (d : BasisPair k W)

def cost := detValue v b.fst b.snd - l * finrank k V

def sub (A : Submodule k V) : BasisPair k A :=
  ⟨restrictionBasis v hv b.fst A, restrictionBasis v hv b.snd A⟩

def part (A : Submodule k V) := (b.sub v hv A).cost v l

def Restricts (i : W →ₗ[k] V) : Prop :=
  (∀ x, coordSupNorm v d.fst x = coordSupNorm v b.fst (i x)) ∧
  (∀ x, coordSupNorm v d.snd x = coordSupNorm v b.snd (i x))

def Projects (p : V →ₗ[k] W) : Prop :=
  ((∀ x, coordSupNorm v d.fst (p x) ≤ coordSupNorm v b.fst x) ∧
    ∀ y, ∃ x, p x = y ∧ coordSupNorm v b.fst x ≤ coordSupNorm v d.fst y) ∧
  ((∀ x, coordSupNorm v d.snd (p x) ≤ coordSupNorm v b.snd x) ∧
    ∀ y, ∃ x, p x = y ∧ coordSupNorm v b.snd x ≤ coordSupNorm v d.snd y)

theorem restrict_sub (A : Submodule k V) : b.Restricts v (b.sub v hv A) A.subtype :=
  ⟨restrictionBasis_norm v hv b.fst A, restrictionBasis_norm v hv b.snd A⟩

variable {v b d}

omit [Module.Finite k V] in
include hv in
theorem Restricts.equiv (e : W ≃ₗ[k] V) (h : b.Restricts v d e.toLinearMap) :
    d.cost v l = b.cost v l := by
  let t := (d.fst.map e).indexEquiv b.fst
  have he : detValue v b.fst b.snd =
      detValue v ((d.fst.map e).reindex t) ((d.snd.map e).reindex t) := by
    apply detValue_congr _ hv
    · intro x
      rw [coordSupNorm_reindex]
      change _ = coordSupNorm v d.fst (e.symm x)
      rw [h.1, LinearEquiv.coe_coe, e.apply_symm_apply]
    · intro x
      rw [coordSupNorm_reindex]
      change _ = coordSupNorm v d.snd (e.symm x)
      rw [h.2, LinearEquiv.coe_coe, e.apply_symm_apply]
  rw [cost, cost, he, detValue_reindex, detValue_map]
  exact congrArg (fun n : ℕ => detValue v d.fst d.snd - l * n) e.finrank_eq

theorem Restricts.cost_eq {i : W →ₗ[k] V} (h : b.Restricts v d i)
    (hi : Function.Injective i) {A : Submodule k V} (he : LinearMap.range i = A) :
    d.cost v l = b.part v hv l A := by
  subst A
  let e := LinearEquiv.ofInjective i hi
  have hr := b.restrict_sub v hv (LinearMap.range i)
  exact Restricts.equiv hv l e (b := b.sub v hv _) ⟨fun x => (h.1 x).trans (hr.1 (e x)).symm,
    fun x => (h.2 x).trans (hr.2 (e x)).symm⟩

theorem Projects.cost_eq {p : V →ₗ[k] W} (h : b.Projects v d p) {A : Submodule k V}
    (he : LinearMap.ker p = A) : b.cost v l = b.part v hv l A + d.cost v l := by
  subst A
  have hp : Function.Surjective p := fun y => (h.1.2 y).imp fun _ hx => hx.1
  have hr := b.restrict_sub v hv (LinearMap.ker p)
  have hdim := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp, finrank_top] at hdim
  have hh := detValue_exact v hv (LinearMap.ker p).subtype_injective
    (LinearMap.exact_subtype_ker_map p)
    (show InducedBases v _ _ b.fst (b.sub v hv (LinearMap.ker p)).fst d.fst from
      ⟨hr.1, h.1.1, h.1.2⟩)
    (show InducedBases v _ _ b.snd (b.sub v hv (LinearMap.ker p)).snd d.snd from
      ⟨hr.2, h.2.1, h.2.2⟩)
  unfold part cost
  rw [hh, ← hdim, Nat.cast_add]
  ring

theorem Projects.part_eq [Module.Finite k W] {p : V →ₗ[k] W} (h : b.Projects v d p) (A : Submodule k W) :
    b.part v hv l (A.comap p) = b.part v hv l (LinearMap.ker p) + d.part v hv l A := by
  let i := (A.comap p).subtype
  let r := p.restrict (p := A.comap p) (q := A) (fun _ h => h)
  have hb := b.restrict_sub v hv (A.comap p)
  have hd := d.restrict_sub v hv A
  have hp : (b.sub v hv (A.comap p)).Projects v (d.sub v hv A) r := by
    constructor
    · constructor
      · intro x
        rw [hb.1, hd.1]
        exact h.1.1 _
      · intro y
        obtain ⟨x, hx, hl⟩ := h.1.2 y.val
        refine ⟨⟨x, show p x ∈ A from hx.symm ▸ y.property⟩, Subtype.ext hx, ?_⟩
        rw [hb.1, hd.1]
        exact hl
    · constructor
      · intro x
        rw [hb.2, hd.2]
        exact h.2.1 _
      · intro y
        obtain ⟨x, hx, hl⟩ := h.2.2 y.val
        refine ⟨⟨x, show p x ∈ A from hx.symm ▸ y.property⟩, Subtype.ext hx, ?_⟩
        rw [hb.2, hd.2]
        exact hl
  let j := i.comp (LinearMap.ker r).subtype
  have he : LinearMap.range j = LinearMap.ker p := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact congrArg Subtype.val (LinearMap.mem_ker.mp y.property)
    · intro hx
      have he := LinearMap.mem_ker.mp hx
      exact ⟨⟨⟨x, show p x ∈ A by rw [he]; exact A.zero_mem⟩, LinearMap.mem_ker.mpr
        (Subtype.ext he)⟩, rfl⟩
  have hj := (b.sub v hv (A.comap p)).restrict_sub v hv (LinearMap.ker r)
  have hj' : b.Restricts v ((b.sub v hv (A.comap p)).sub v hv (LinearMap.ker r)) j :=
    ⟨fun x => (hj.1 x).trans (hb.1 _), fun x => (hj.2 x).trans (hb.2 _)⟩
  exact (hp.cost_eq hv l rfl).trans (congrArg (· + d.part v hv l A)
    (hj'.cost_eq hv l ((A.comap p).subtype_injective.comp (LinearMap.ker r).subtype_injective) he))

include hv in
theorem two {p : V →ₗ[k] W} {i : U →ₗ[k] V} {a : BasisPair k U}
    (hp : b.Projects v d p) (hi : b.Restricts v a i)
    (hin : Function.Injective i) (he : LinearMap.range i = LinearMap.ker p) :
    b.cost v l = a.cost v l + d.cost v l := by
  rw [hp.cost_eq hv l rfl, hi.cost_eq hv l hin he]

/-- Keep the entire quotient by A. Restrict to the intersection
in the original space, and to the image of A after quotienting by
B. The three costs add to the old cost plus the full defect. -/
theorem three {S T : Type*} [AddCommGroup S] [Module k S] [Module.Finite k S]
    [AddCommGroup T] [Module k T]
    {a : BasisPair k U} {r : BasisPair k S} {z : BasisPair k T}
    {A B : Submodule k V} (hs : SplitsSum v b.snd A B)
    {p : V →ₗ[k] W} {q : V →ₗ[k] S} {i : U →ₗ[k] V} {j : T →ₗ[k] S}
    (hp : b.Projects v d p) (hA : LinearMap.ker p = A)
    (hq : b.Projects v r q) (hB : LinearMap.ker q = B)
    (hi : b.Restricts v a i) (hin : Function.Injective i) (hei : LinearMap.range i = A ⊓ B)
    (hj : r.Restricts v z j) (hjn : Function.Injective j) (hej : LinearMap.range j = A.map q) :
    b.cost v l + (FiltrationSquare.ofSubmodules v hv b.fst b.snd A B hs).theta =
      d.cost v l + a.cost v l + z.cost v l := by
  have h := hq.part_eq hv l (A.map q)
  rw [Submodule.comap_map_eq, hB] at h
  have ht : (FiltrationSquare.ofSubmodules v hv b.fst b.snd A B hs).theta =
      b.part v hv l (A ⊔ B) + b.part v hv l (A ⊓ B) - b.part v hv l A - b.part v hv l B := by
    have hf : (finrank k ↥(A ⊔ B) : ℝ) + finrank k ↥(A ⊓ B) = finrank k A + finrank k B := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B
    change restrictedChange _ _ _ _ _ + restrictedChange _ _ _ _ _ -
      restrictedChange _ _ _ _ _ - restrictedChange _ _ _ _ _ = _
    unfold part cost sub restrictedChange
    dsimp only
    linarith [congrArg (fun x => l * x) hf]
  rw [ht, hp.cost_eq hv l hA, hi.cost_eq hv l hin hei, hj.cost_eq hv l hjn hej, h]
  ring

end BasisPair
end CatLib.Frobenius
