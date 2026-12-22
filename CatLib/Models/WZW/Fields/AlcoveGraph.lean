/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:43:01 +08:00
-/
module

public import CatLib.Models.WZW.Fields.FusionGraph

/-! # Symmetries of weighted affine label graphs -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.AlcoveGraph
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {t : DynkinType} {k : ℕ} {J : Type}
local notation "O" => Weight.vacuum t k
local notation "L" => Weight t k
local notation "I" => Fin (t.rank+1)

def marks (t : DynkinType) : Fin (t.rank+1) → ℤ := Fin.cases 1 (fun i => t.comark i)

def coords (a : L) : I → ℤ := Fin.cases ((k : ℤ) - t.level a.val) a.degree

def extend (t : DynkinType) (d : Fin t.rank → ℤ) : Fin (t.rank+1) → ℤ :=
  Fin.cases (-t.signedLevel d) d

@[simp] theorem coords_succ (a : L) (i : Fin t.rank) : coords a i.succ = a.degree i := by
  simp [coords]

theorem nonneg (a : L) (i : I) : 0 ≤ coords a i := by
  cases i using Fin.cases with
  | zero => simpa [coords] using a.property
  | succ i => simp [Weight.degree]

theorem inj : Function.Injective (coords (t := t) (k := k)) := by
  intro a b e
  apply Weight.degree_injective
  ext i
  simpa only [coords_succ] using congrFun e i.succ

theorem sum (a : L) : ∑ i, marks t i * coords a i = k := by
  rw [Fin.sum_univ_succ]
  simp [marks,coords,level,Weight.degree]

theorem realize (f : I → ℤ) (p : ∀ i, 0 ≤ f i) (q : ∑ i, marks t i * f i = k) :
    ∃ a : L, coords a = f := by
  let x (i : Fin t.rank) := (f i.succ).toNat
  have s : f 0 + (t.level x : ℤ) = k := by
    rw [Fin.sum_univ_succ] at q
    simpa [level,marks,x,Int.toNat_of_nonneg (p _)] using q
  have h : t.level x ≤ k := by have := p 0; omega
  refine ⟨⟨x,h⟩,?_⟩
  ext i
  cases i using Fin.cases with
  | zero => change (k : ℤ) - t.level x = _; omega
  | succ i =>
    rw [coords_succ]
    exact Int.toNat_of_nonneg (p _)

theorem translate (a b : L) (d : Fin t.rank → ℤ) :
    b.degree = a.degree + d ↔ coords b = coords a + extend t d := by
  constructor
  · intro e
    ext i
    cases i using Fin.cases with
    | zero =>
      have h := congrArg t.signedLevel e
      change t.signedLevel (fun i => (b.val i : ℤ)) =
        t.signedLevel ((fun i => (a.val i : ℤ)) + d) at h
      rw [map_add,signedLevel_cast,signedLevel_cast] at h
      simp [coords,extend,h]
      ring
    | succ i => simp [e,extend]
  · intro e
    ext i
    simpa [extend] using congrFun e i.succ

theorem move (a : L) (d : Fin t.rank → ℤ) (h : ∀ i, 0 ≤ coords a i + extend t d i) :
    ∃ b : L, b.degree = a.degree + d := by
  have z : ∑ i, marks t i * extend t d i = 0 := by
    rw [Fin.sum_univ_succ]
    simp [marks,extend,signedLevel,mul_comm]
  obtain ⟨b,e⟩ := realize (t := t) (k := k) (coords a + extend t d) h
    (by simp only [Pi.add_apply,mul_add,sum_add_distrib,z,sum,add_zero])
  exact ⟨b,(translate _ _ _).mpr e⟩

theorem permute (p : Equiv.Perm (I)) (m : ∀ i, marks t (p i) = marks t i) :
    ∃ f : Equiv.Perm (L), ∀ a i, coords (f a) i = coords a (p i) := by
  have h (a : L) : ∃ b : L, coords b = fun i => coords a (p i) := by
    refine realize _ (fun i => nonneg a _) ?_
    have e := Equiv.sum_comp p (fun i => marks t i * coords a i)
    simpa only [m,sum] using e
  choose f hf using h
  have r : Function.Injective f := by
    intro a b e
    apply inj
    ext i
    obtain ⟨j,rfl⟩ := p.surjective i
    exact congrFun ((hf a).symm.trans (by rw [e,hf])) j
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp r),fun a i => congrFun (hf a) i⟩

end CatLib.WZW.AlcoveGraph
