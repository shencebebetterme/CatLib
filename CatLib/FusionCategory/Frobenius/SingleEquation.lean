/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:17:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairCentral

/-! # A single exceptional equation at the boundary rank threshold

After choosing a basis among the local primitives, each omitted basis
index needs two distinct coordinates used by no other omitted index,
unless one primitive solves every equation but one. At equality all
basis coordinates have this property. Commutation and periodicity then
force the equations between basis vectors to vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {α E : Type} [AddCommGroup E] [Module ℂ E]
    {v : α → E} {F : α → α → End ℂ E}

theorem PairLaws.square (laws : PairLaws F) (i j : α) (x : E)
    (h : F i j (F i j x) = 0) : F i j x = 0 := by
  obtain ⟨r,hr,per⟩ := laws.period i j
  have pow (n : ℕ) : ((F i j + 1)^n) x = (n : ℂ) • F i j x + x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',End.mul_apply,ih,LinearMap.add_apply,End.one_apply,map_add,map_smul,
        h,smul_zero,zero_add,Nat.cast_succ,add_smul,one_smul]
      abel
  have eq := pow r
  rw [per,End.one_apply] at eq
  exact (smul_eq_zero.mp (add_right_cancel (eq.symm.trans (zero_add x).symm))).resolve_left
    (Nat.cast_ne_zero.mpr hr.ne')

private theorem off_basis {κ : Type} [Fintype κ] (t : κ → α) (inj : Function.Injective t)
    (support : ∀ i j k, k ≠ i → k ≠ j → F i j (v k) = 0)
    (laws : PairLaws F) (total : Submodule.span ℂ (Set.range (v ∘ t)) = ⊤)
    (hit : ∀ k, ∃ a, a ∉ Set.range t ∧ F a (t k) (v a) ≠ 0 ∧ F a (t k) (v (t k)) ≠ 0) :
    ∀ i j, F (t i) (t j) = 0 := by
  intro i j
  by_cases ne : i = j
  · rw [ne,laws.diag]
  let D := F (t i) (t j)
  have kill (k l : κ) (e : D = F (t k) (t l)) (x : E) (c : κ → ℂ)
      (eq : ∑ m, c m • v (t m) = D x) : c k = 0 := by
    obtain ⟨a,ha,h,u⟩ := hit k
    let A := F a (t k)
    have comm : Commute A D := by
      rw [e,show A = _ from laws.symm a (t k)]
      exact laws.touch _ _ _
    have calcA (y : κ → ℂ) :
        A (∑ m, y m • v (t m)) = y k • A (v (t k)) := by
      rw [map_sum,Finset.sum_eq_single k,map_smul]
      · intro m _ diff
        rw [map_smul,show A (v (t m)) = 0 from support _ _ _
          (fun e => ha ⟨m,e⟩) (inj.ne diff),smul_zero]
      simp
    have expand (w : E) : ∃ y : κ → ℂ, ∑ m, y m • v (t m) = w := by
      apply (Submodule.mem_span_range_iff_exists_fun ℂ (v := v ∘ t)).mp
      rw [total]; trivial
    obtain ⟨b,hb⟩ := expand (v a)
    have nz : b k ≠ 0 :=
      (smul_ne_zero_iff.mp (show b k • A (v (t k)) ≠ 0 by rw [← calcA,hb]; exact h)).1
    have d : D (A (v (t k))) = 0 := by
      have da : D (v a) = 0 := support _ _ _ (fun e => ha ⟨i,e.symm⟩) (fun e => ha ⟨j,e.symm⟩)
      have z : D (A (v a)) = 0 := by rw [← End.mul_apply,← comm.eq,End.mul_apply,da,map_zero]
      rw [← hb,calcA,map_smul] at z
      exact (smul_eq_zero.mp z).resolve_left nz
    obtain ⟨b',hb'⟩ := expand x
    have z : A (D x) = 0 := by
      rw [← End.mul_apply,comm.eq,End.mul_apply,← hb',calcA,map_smul,d,smul_zero]
    rw [← eq,calcA] at z
    exact (smul_eq_zero.mp z).resolve_right u
  apply LinearMap.ext
  intro x
  apply laws.square
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := v ∘ t)).mp
    (show D x ∈ Submodule.span ℂ (Set.range (v ∘ t)) by rw [total]; trivial)
  change ∑ m, c m • v (t m) = D x at e
  change D (D x) = 0
  rw [← e,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_smul]
  by_cases a : k = i
  · rw [a,kill i j rfl x c e,zero_smul]
  by_cases b : k = j
  · rw [b,kill j i (laws.symm _ _) x c e,zero_smul]
  rw [show D (v (t k)) = 0 from support _ _ _ (inj.ne a) (inj.ne b),smul_zero]

/-- At and above the threshold, one vector satisfies every equation
except possibly the one joining its index to a single other index. -/
theorem single_equation [Fintype α] [FiniteDimensional ℂ E]
    (support : ∀ i j k, k ≠ i → k ≠ j → F i j (v k) = 0)
    (laws : PairLaws F) (size : 0 < Fintype.card α)
    (dim : 3 * finrank ℂ E ≤ 2 * Fintype.card α) :
    ∃ i j, ∀ k, k ≠ j → F i k (v i) = 0 := by
  by_contra! no
  obtain ⟨κ,t,inj,sp,ind⟩ := exists_linearIndependent' ℂ v
  let _ := Fintype.ofInjective t inj
  let I := ↥((Set.range t)ᶜ)
  let _ : Fintype I := inferInstanceAs (Fintype ↥((Set.range t)ᶜ))
  let a : I → α := Subtype.val
  have ai : Function.Injective a := Subtype.val_injective
  have disj (i : I) (k : κ) : a i ≠ t k := fun e => i.property ⟨k,e.symm⟩
  have expand (i : I) : ∃ c : κ → ℂ, ∑ k, c k • v (t k) = v (a i) := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ (v := v ∘ t)).mp
    rw [sp]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose c hc using expand
  have basis_hit (i : I) (j : α) (h : F (a i) j (v (a i)) ≠ 0) : j ∈ Set.range t := by
    by_contra m
    apply h
    rw [← hc i,map_sum]
    exact Finset.sum_eq_zero fun k _ => by
      rw [map_smul,support _ _ _ (disj i k).symm (fun e => m ⟨k,e⟩),smul_zero]
  have hit (i : I) : ∃ p : Bool → κ, Function.Injective p ∧
      ∀ b, F (a i) (t (p b)) (v (a i)) ≠ 0 := by
    obtain ⟨j,_,h⟩ := no (a i) (a i)
    obtain ⟨k,rfl⟩ := basis_hit i j h
    obtain ⟨l,ne,h'⟩ := no (a i) (t k)
    obtain ⟨m,rfl⟩ := basis_hit i l h'
    have d : m ≠ k := fun e => ne (congrArg t e)
    refine ⟨fun b => if b then m else k,?_,?_⟩
    · intro x y
      cases x <;> cases y <;> simp [d,d.symm]
    rintro (_|_)
    · exact h
    exact h'
  choose p pi hp using hit
  have calcF (i j : I) (b : Bool) : F (a i) (t (p i b)) (v (a j)) =
      c j (p i b) • F (a i) (t (p i b)) (v (t (p i b))) := by
    rw [← hc j,map_sum,Finset.sum_eq_single (p i b),map_smul]
    · intro k _ ne
      rw [map_smul,support _ _ _ (disj i k).symm (inj.ne ne),smul_zero]
    simp
  have nz (i : I) (b : Bool) := smul_ne_zero_iff.mp ((calcF i i b) ▸ hp i b :
      c i (p i b) • F (a i) (t (p i b)) (v (t (p i b))) ≠ 0)
  have other {i j : I} (ne : j ≠ i) (b : Bool) : c j (p i b) = 0 := by
    have h := (calcF i j b).symm.trans (support _ _ _ (ai.ne ne) (disj j _))
    exact (smul_eq_zero.mp h).resolve_right (nz i b).2
  let u : I × Bool → κ := fun x => p x.1 x.2
  have ui : Function.Injective u := by
    rintro ⟨i,b⟩ ⟨j,d⟩ e
    change p i b = p j d at e
    by_cases ne : i ≠ j
    · exact ((nz i b).1 (e.symm ▸ other ne d)).elim
    have := not_ne_iff.mp ne
    subst j
    rw [pi i e]
  have l := ind.fintype_card_le_finrank
  have card : Fintype.card I = Fintype.card α - Fintype.card κ := by
    unfold I
    rw [Fintype.card_compl_set,Set.card_range_of_injective inj]
  have bound := Fintype.card_le_of_injective u ui
  rw [Fintype.card_prod,Fintype.card_bool] at bound
  have eq : Fintype.card κ = finrank ℂ E := by omega
  have onto := ((Fintype.bijective_iff_injective_and_card u).mpr
    ⟨ui,by rw [Fintype.card_prod,Fintype.card_bool]; omega⟩).2
  have off := off_basis t inj support laws (ind.span_eq_top_of_card_eq_finrank' eq) (by
    intro k
    obtain ⟨⟨i,b⟩,rfl⟩ := onto k
    exact ⟨a i,i.property,hp i b,(nz i b).2⟩)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  let k := p i false
  obtain ⟨j,ne,h⟩ := no (t k) (a i)
  by_cases m : j ∈ Set.range t
  · obtain ⟨z,rfl⟩ := m
    rw [off] at h
    exact h rfl
  have s := support (t k) j (a i) (disj i _) ne.symm
  rw [← hc i,map_sum,Finset.sum_eq_single k,map_smul] at s
  · exact (smul_ne_zero (nz i false).1 h) s
  · intro z _ diff
    rw [map_smul,support _ _ _ (inj.ne diff) (fun e => m ⟨z,e⟩),smul_zero]
  simp

end CatLib.Frobenius.Boundary
