/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:25:42 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.HopfAlgebra
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Convolution on filtered coalgebras and the associated graded -/

public section
namespace CatLib.SplitGrading
open TensorProduct Coalgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (p : SplitGrading k V)

theorem bounded [FiniteDimensional k V] : ∃ n, p.stage n = ⊤ := by
  have h : ⊤ ≤ ⨆ n, p.stage n := by
    intro x _
    obtain ⟨n,h⟩ := p.exhaustive x
    exact le_iSup p.stage n h
  have hc := (Submodule.fg_iff_compact _).mp (Module.Finite.fg_top (R := k) (M := V))
  obtain ⟨s,hs⟩ := hc.exists_finset_of_le_iSup p.stage h
  exact ⟨s.sup id,top_unique (hs.trans (iSup₂_le fun i hi =>
    p.stage_mono (Finset.le_sup (f := id) hi)))⟩

variable [Coalgebra k V] [p.IsFilteredCoalgebra] {A : Type*} [Ring A] [Algebra k A]

theorem conv_zero_stage {g : WithConv (V →ₗ[k] A)}
    (h : ∀ x ∈ p.stage 0, g.ofConv x = 0) (n : ℕ) (x : V) (hx : x ∈ p.stage n) :
    (g^(n+1)).ofConv x = 0 := by
  induction n generalizing x with
  | zero => rw [pow_one]; exact h _ hx
  | succ n ih =>
    rw [pow_succ g (n+1),LinearMap.convMul_apply]
    refine p.tensor_stage_induction p (motive := fun t =>
      LinearMap.mul' k A (TensorProduct.map (g^(n+1)).ofConv g.ofConv t) = 0)
      (p.comul_filtered _ _ hx) ?_ (by simp) ?_ ?_
    · intro i j hij a ha b hb
      rw [map_tmul,LinearMap.mul'_apply]
      by_cases hj : j = 0
      · subst j; rw [h _ hb,mul_zero]
      · rw [ih a (p.stage_mono (by omega : i ≤ n) ha),zero_mul]
    · intro a b ha hb; simp [ha,hb]
    · intro r a ha; simp [ha]

theorem conv_nilpotent [FiniteDimensional k V] {g : WithConv (V →ₗ[k] A)}
    (h : ∀ x ∈ p.stage 0, g.ofConv x = 0) : IsNilpotent g := by
  obtain ⟨n,hn⟩ := p.bounded
  exact ⟨n+1,WithConv.ext (LinearMap.ext fun x => p.conv_zero_stage h n x (hn.symm ▸ trivial))⟩

variable (q : SplitGrading k A) [q.IsFilteredAlgebra]
    {f g : WithConv (V →ₗ[k] A)}

theorem conv_filtered (hf : p.Filtered q f.ofConv) (hg : p.Filtered q g.ofConv) :
    p.Filtered q (f*g).ofConv :=
  q.mul_filtered.comp ((tensor_filtered _ _ _ _ hf hg).comp p.comul_filtered)

theorem gr_conv (hf : p.Filtered q f.ofConv) (hg : p.Filtered q g.ofConv) :
    p.gr q (f*g).ofConv =
      (toConv (show p.Graded →ₗ[k] q.Graded from p.gr q f.ofConv) *
        toConv (show p.Graded →ₗ[k] q.Graded from p.gr q g.ofConv)).ofConv := by
  rw [LinearMap.convMul_def,ofConv_toConv,
    gr_comp _ _ _ ((tensor_filtered _ _ _ _ hf hg).comp p.comul_filtered) q.mul_filtered,
    gr_comp _ _ _ p.comul_filtered (tensor_filtered _ _ _ _ hf hg),gr_map _ _ _ _ hf hg,
    LinearMap.convMul_def,q.mul'_eq]
  rfl

section
variable {B : Type*} [Ring B] [HopfAlgebra k B] (b : SplitGrading k B) [b.IsFilteredAlgebra]
local notation "F" => WithConv (V →ₗ[k] B)
local notation "G" => WithConv (p.Graded →ₗ[k] b.Graded)

omit [p.IsFilteredCoalgebra] in
theorem conv_one_filtered : p.Filtered b (1 : F).ofConv :=
  (filtered_of_homogeneous _ _ b.unit_homogeneous).comp p.counit_filtered

theorem gr_conv_one : p.gr b (1 : F).ofConv = (1 : G).ofConv := by
  rw [LinearMap.convOne_def,ofConv_toConv,
    gr_comp _ _ _ p.counit_filtered (filtered_of_homogeneous _ _ b.unit_homogeneous),
    gr_eq_of_homogeneous _ _ b.unit_homogeneous,LinearMap.convOne_def,b.linearMap_eq]
  rfl

theorem gr_conv_pow {a : WithConv (V →ₗ[k] B)} {c : WithConv (p.Graded →ₗ[k] b.Graded)}
    (ha : p.Filtered b a.ofConv) (e : p.gr b a.ofConv = c.ofConv) (n : ℕ) :
    p.Filtered b (a^n).ofConv ∧ p.gr b (a^n).ofConv = (c^n).ofConv := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact ⟨p.conv_one_filtered b,p.gr_conv_one b⟩
  | succ n ih =>
    rw [pow_succ,pow_succ]
    refine ⟨p.conv_filtered b ih.1 ha,?_⟩
    rw [p.gr_conv b ih.1 ha,ih.2,e]

theorem gr_conv_nilpotent_iff [FiniteDimensional k V]
    {a : WithConv (V →ₗ[k] B)} {c : WithConv (p.Graded →ₗ[k] b.Graded)}
    (ha : p.Filtered b a.ofConv) (e : p.gr b a.ofConv = c.ofConv) :
    IsNilpotent a ↔ IsNilpotent c := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,WithConv.ext ?_⟩
    rw [← (p.gr_conv_pow b ha e n).2,hn]
    exact p.gr_eq_of_homogeneous b (fun i x _ => by simp)
  · rintro ⟨n,hn⟩
    obtain ⟨hf,he⟩ := p.gr_conv_pow b ha e n
    rw [hn] at he
    have h : IsNilpotent (a^n) := by
      apply p.conv_nilpotent
      intro x hx
      have r := p.gr_proj b hf hx
      have hm := hf _ _ hx
      rw [stage_zero] at hm hx
      rw [p.proj_same hx,b.proj_same hm,he] at r
      exact r.symm
    obtain ⟨m,hm⟩ := h
    exact ⟨n*m,by rw [pow_mul,hm]⟩

end

end CatLib.SplitGrading
