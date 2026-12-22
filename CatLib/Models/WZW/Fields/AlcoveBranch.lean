/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:43:59 +08:00
-/
module

public import CatLib.Models.WZW.Fields.AlcoveGraph

/-! # A branching criterion from single occupied nodes -/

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

def Enabled (t : DynkinType) (i : Fin (t.rank+1)) (d : Fin t.rank → ℤ) :=
  ∀ x, 0 ≤ (if i = x then 1 else 0) + extend t d x

instance (i : I) (d : Fin t.rank → ℤ) : Decidable (Enabled t i d) := by
  unfold Enabled
  infer_instance

structure Symmetry (t : DynkinType) (d : J → Fin t.rank → ℤ)
    (p : Fin (t.rank+1) → Fin (t.rank+1)) : Prop where
  inj : ∀ i j, p i = p j → i = j
  marks_eq : ∀ i, marks t (p i) = marks t i
  step : ∀ j, ∃ u, ∀ i, extend t (d j) (p i) = extend t (d u) i

structure Moves (v : L) (d : J → Fin t.rank → ℤ) : Prop where
  generate : Generating v
  mult_eq : ∀ a b, mult v a b = if ∃ j, b.degree = a.degree + d j then 1 else 0
  inj : ∀ i j, d i = d j → i = j
  away : ∀ i j, Enabled t i (d j) → extend t (d j) i < 0
  exists_move : ∀ i, ∃ j, Enabled t i (d j)
  symmetry : ∀ i j, Enabled t i (d j) → (∀ u, Enabled t i (d u) → u = j) →
    ∃ p, Symmetry t d p ∧ p 0 = i

variable [Fintype J] {v : Weight t k} {d : J → Fin t.rank → ℤ}

theorem corner (g : Moves v d) (a : L) (p : I → I) (h : Symmetry t d p)
    (e : ∀ i, i ≠ p 0 → coords a i = 0) : a.qdim = 1 := by
  let r := Equiv.ofBijective p (Finite.injective_iff_bijective.mp (fun _ _ => h.inj _ _))
  obtain ⟨f,hf⟩ := permute (k := k) r h.marks_eq
  have zero : f a = O := by
    apply Weight.degree_injective
    ext i
    rw [← coords_succ,hf]
    exact e _ (r.injective.ne (Fin.succ_ne_zero i))
  choose u hu using h.step
  have ui : Function.Injective u := by
    intro i j eq
    apply g.inj
    ext x
    obtain ⟨y,hy⟩ : ∃ y, p y = x.succ := r.surjective x.succ
    have m := hu i y
    rw [eq,← hu j,hy] at m
    simpa [extend] using m
  have m (x y : L) : mult v (f x) (f y) = mult v x y := by
    rw [g.mult_eq,g.mult_eq]
    congr 1
    apply propext
    simp_rw [translate]
    constructor
    · rintro ⟨j,z⟩
      obtain ⟨i,rfl⟩ := (Finite.injective_iff_surjective.mp ui) j
      refine ⟨i,?_⟩
      ext l
      obtain ⟨b,rfl⟩ := r.surjective l
      have w := congrFun z b
      rw [Pi.add_apply,hf,hf,← hu] at w
      exact w
    · rintro ⟨i,z⟩
      refine ⟨u i,?_⟩
      ext l
      rw [Pi.add_apply,hf,hf,← hu,z]
      rfl
  rw [← g.generate.symmetry f m a,zero,Weight.qdim_vacuum]

theorem branch (g : Moves v d) (a : L) (h : a.qdim ≠ 1) :
    ∃ z, z ≠ O ∧ mult z v v ≠ 0 ∧ mult z a a ≠ 0 := by
  obtain ⟨i,r⟩ : ∃ i, coords a i ≠ 0 := by
    by_contra! m
    have u : a = O := by
      apply Weight.degree_injective
      ext x
      rw [← coords_succ]
      exact m _
    exact h (by rw [u,Weight.qdim_vacuum])
  obtain ⟨j,p⟩ := g.exists_move i
  have next (x l) (q : coords a x ≠ 0) (s : Enabled t x (d l)) :
      ∃ b : L, b.degree = a.degree + d l ∧ mult v a b ≠ 0 := by
    have lb (y) : (if x = y then 1 else 0) ≤ coords a y := by
      have := nonneg a y
      split <;> subst_vars <;> omega
    obtain ⟨b,e⟩ := move a (d l) fun y => (s y).trans (add_le_add_left (lb y) _)
    exact ⟨b,e,by rw [g.mult_eq,ite_eq_left ⟨_,e⟩]; exact one_ne_zero⟩
  obtain ⟨b,m,n⟩ := next i j r p
  by_contra no
  have unique (x l) (q : coords a x ≠ 0) (s : Enabled t x (d l)) : l = j := by
    obtain ⟨c,f,u⟩ := next x l q s
    have eq : c = b := Classical.byContradiction fun e => no (common_diagonal e u n)
    exact g.inj _ _ (add_left_cancel (f.symm.trans ((congrArg Weight.degree eq).trans m)))
  obtain ⟨w,y,z⟩ := g.symmetry i j p (fun l => unique i l r)
  apply h
  apply corner g a w y
  intro x diff
  rw [z] at diff
  by_contra q
  obtain ⟨l,s⟩ := g.exists_move x
  rw [unique x l q s] at s
  have u := s i
  rw [ite_eq_right diff,zero_add] at u
  exact (g.away i j p).not_ge u

end CatLib.WZW.AlcoveGraph
