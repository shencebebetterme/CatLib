/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:18:39 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeComparison

/-! # Extracting a single summand from a character comparison

The difference between the two dimension-weighted multiplicities
annihilates every available probe. In particular, a probe supported on
a single remaining candidate determines its weighted multiplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Limits Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (hk : 1 ≤ k) (a b : Weight t k)
  {m : ℕ} (f : Fin m → Weight t (k+1))
  (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).closedModule hk)

def closedLabel (c : Weight t k) : Weight t (k+1) := ⟨c.val,Nat.le_succ_of_le c.property⟩

theorem closedLabel_injective : Function.Injective (closedLabel (t := t) (k := k)) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Weight t (k+1) => z.val) h)

/-- Difference of weighted multiplicities at a possible highest weight. -/
def probeDifference (x : Weight t (k+1)) : ℂ :=
  (a.qdim : ℂ) * (∑ i, if f i = x then t.probeValue k ((f i).closedModule hk) 0 else 0) -
  t.probeValue k a.integrableModule 0 *
    ∑ c : Weight t k, if closedLabel c = x then t.verlinde k b a c * (c.qdim : ℂ) else 0

include e in
theorem probeDifference_sum (hb : b.HasAlcoveCharacter)
    {g : (Fin t.rank → ℕ) → ℂ} (hg : g ∈ t.probeSpace k) :
    ∑ x, probeDifference hk a b f x * g x.val = 0 := by
  simp only [probeDifference, sub_mul, sum_sub_distrib, mul_assoc, sum_mul,
    ite_mul, zero_mul, ← mul_sum]
  rw [sum_comm, sum_comm (s := univ (α := Weight t (k+1)))]
  simp only [sum_ite_eq, mem_univ, ite_true, sub_eq_zero]
  simpa only [mul_assoc, closedLabel] using compare_probes hk a b hb f e hg

include e in
theorem isolate_probe (hb : b.HasAlcoveCharacter)
    (x : Weight t (k+1)) {g : (Fin t.rank → ℕ) → ℂ} (hg : g ∈ t.probeSpace k)
    (hx : g x.val ≠ 0)
    (hs : ∀ y, probeDifference hk a b f y ≠ 0 → g y.val ≠ 0 → y = x) :
    probeDifference hk a b f x = 0 := by
  have he := probeDifference_sum hk a b f e hb hg
  rw [sum_eq_single_of_mem x (mem_univ _) (fun y _ hy =>
    by_contra fun h => hy (hs y (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)))] at he
  exact (mul_eq_zero.mp he).resolve_right hx

theorem probeDifference_support (x : Weight t (k+1)) (hx : probeDifference hk a b f x ≠ 0) :
    (∃ i, f i = x) ∨ ∃ c : Weight t k, closedLabel c = x ∧ t.verlinde k b a c ≠ 0 := by
  by_contra! h
  apply hx
  rw [probeDifference, sum_eq_zero (fun i _ => ite_eq_right (h.1 i)), sum_eq_zero, mul_zero,
    mul_zero, sub_zero]
  intro c _
  split
  · rename_i he
    rw [h.2 c he, zero_mul]
  · rfl

include e in
theorem closed_inclusion_ne_zero (i : Fin m) :
    biproduct.ι (fun i => (f i).closedModule hk) i ≫ e.inv ≠ 0 := by
  intro h
  apply id_nonzero ((f i).closedModule hk)
  have he := h =≫ e.hom ≫ biproduct.π (fun i => (f i).closedModule hk) i
  simpa only [Category.assoc, e.inv_hom_id_assoc, biproduct.ι_π_self, Limits.zero_comp] using he

theorem probeDifference_wall (i : Fin m) (hi : t.level (f i).val = k+1)
    (hz : probeDifference hk a b f (f i) = 0) :
    t.probeValue k ((f i).closedModule hk) 0 = 0 := by
  have ne (c : Weight t k) : closedLabel c ≠ f i := by
    intro h
    rw [← h] at hi
    exact (Nat.ne_of_lt (Nat.lt_succ_of_le c.property)) hi
  simp only [probeDifference, ne, ite_false, sum_const_zero, mul_zero, sub_zero] at hz
  let s := univ.filter (fun j => f j = f i)
  have hs : (s.card : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (show s.Nonempty from ⟨i, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)).ne'
  rw [← sum_filter, sum_congr (s₂ := s) (g := fun _ => t.probeValue k ((f i).closedModule hk) 0)
      rfl (fun j hj => by rw [(mem_filter.mp hj).2]), sum_const, nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (Complex.ofReal_ne_zero.mpr a.qdim_pos.ne'))).resolve_left hs

theorem probeDifference_interior (c : Weight t k) :
    probeDifference hk a b f (closedLabel c) =
      (a.qdim : ℂ) * (∑ i, if f i = closedLabel c then t.probeValue k ((f i).closedModule hk) 0 else 0)
        - t.probeValue k a.integrableModule 0 * (t.verlinde k b a c * (c.qdim : ℂ)) := by
  simp [probeDifference, closedLabel_injective.eq_iff]

theorem occurs_of_probeDifference (c : Weight t k) (hv : t.verlinde k b a c ≠ 0)
    (hz : probeDifference hk a b f (closedLabel c) = 0) : ∃ i, f i = closedLabel c := by
  by_contra! h
  rw [probeDifference_interior] at hz
  simp only [h, ite_false, sum_const_zero, mul_zero, zero_sub, neg_eq_zero] at hz
  exact mul_ne_zero (probeValue_ne_zero a) (mul_ne_zero hv (Complex.ofReal_ne_zero.mpr c.qdim_pos.ne')) hz

include e in
theorem retract_of_probeDifference (c : Weight t k) (hv : t.verlinde k b a c ≠ 0)
    (hz : probeDifference hk a b f (closedLabel c) = 0) :
    Nonempty (Retract c.integrableModule (a.integrableModule ⊗ b.integrableModule)) := by
  obtain ⟨i,hi⟩ := occurs_of_probeDifference hk a b f c hv hz
  let V := fun i => (f i).closedModule hk
  let d : c.integrableModule ≅ V i := eqToIso (by unfold V; rw [hi]; rfl)
  let r : Retract (V i) (⨁ V) := ⟨biproduct.ι V i,biproduct.π V i,biproduct.ι_π_self _ _⟩
  exact ⟨(Retract.ofIso d).trans (r.trans (Retract.ofIso e.symm))⟩

end CatLib.WZW.DynkinType
