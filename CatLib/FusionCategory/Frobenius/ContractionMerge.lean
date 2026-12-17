/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:43:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContractionPartition
public import CatLib.FusionCategory.Frobenius.ContractionScale
public import CatLib.FusionCategory.Frobenius.ContractionSlice

/-! # Exact summation under a contraction of vertices -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open Function
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {E V : Type} [DecidableEq E] [DecidableEq V]
    {t : Finset V} {s : Finset E} {O I : V → Finset E} {u v : V} {e : E}
variable {D : E → Type} [∀ e, Fintype (D e)] {k : Type} [Field k]
    {A : Atoms D k} {δ : k} {w : AbsoluteValue k ℝ≥0} {F : V → Table D k}

def eliminate (F : V → Table D k) (e : E) (u v : V) :=
  update F u (if u = v then loop e (F u) else join e (F u) (F v))

variable (ho : Own t s O) (hi : Own t s I)
    (hs : ∀ a ∈ t, Supported (O a) (I a) (F a))
    (hu : u ∈ t) (hv : v ∈ t) (he : e ∈ O u) (hf : e ∈ I v)

include ho hi hs hu hv he hf

theorem eliminate_at (x : Labels D) :
    ∑ i : D e, ∏ a ∈ t, F a (update x e i) (update x e i) =
      ∏ a ∈ insert u (rest t u v), eliminate F e u v a x x := by
  have hx (i : D e) : ∏ a ∈ rest t u v, F a (update x e i) (update x e i) =
      ∏ a ∈ rest t u v, eliminate F e u v a x x := by
    apply Finset.prod_congr rfl
    intro a ha
    have h : Supported (O a) (I a) (F a) := hs a (mem_rest.mp ha).2.2
    rw [eliminate,update_of_ne (mem_rest.mp ha).2.1,
      Supported.drop_out h (outside ho hu hv (.inl he) ha),
      Supported.drop_in h (outside hi hu hv (.inr hf) ha)]
  rw [Finset.prod_insert (by simp [rest]),show eliminate F e u v u =
    (if u = v then loop e (F u) else join e (F u) (F v)) from update_self ..]
  by_cases h : u = v
  · subst v
    rw [ite_eq_left rfl,loop,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hx i,rest,Finset.erase_idem,← Finset.mul_prod_erase t _ hu]
  · have he' : e ∉ O v := fun h' => h (ho.unique _ hu _ hv _ he h')
    have hf' : e ∉ I u := fun h' => h (hi.unique _ hu _ hv _ h' hf)
    rw [ite_eq_right h,join,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hx i,rest,← Finset.mul_prod_erase t _ hu,← Finset.mul_prod_erase (t.erase u) _
      (Finset.mem_erase.mpr ⟨Ne.symm h,hv⟩),Supported.drop_in (hs u hu) hf',
      Supported.drop_out (hs v hv) he',mul_assoc]

variable [Fintype E]

theorem eliminate_sum (x : Labels D) :
    ∑ y ∈ slice s x, ∏ a ∈ t, F a y y =
      ∑ y ∈ slice (s.erase e) x, ∏ a ∈ insert u (rest t u v), eliminate F e u v a y y := by
  rw [sum_edge (ho.sub u hu he)]
  exact Finset.sum_congr rfl fun y _ => eliminate_at ho hi hs hu hv he hf y

end CatLib.Frobenius.Contraction
