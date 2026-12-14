module

public import CatLib.Modular.WZW.TypeCExterior
public import CatLib.Modular.WZW.TypeCSummand
public import CatLib.Modular.WZW.TypeCReverse
public import CatLib.Modular.WZW.ProbeMultiplicity

/-! # Interpolation along type C vector strings

At a root of the generating polynomial the two opposite shifts of a
single coordinate can contribute. Starting at the bottom of this string,
rigidity and multiplicity one determine the negative shift from the
previous positive shift. Interpolation then gives the new positive shift.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Abelian.hasFiniteBiproducts

namespace DynkinType
variable {t : DynkinType} {k : ℕ}

/-- Reversing a multiplicity-one edge preserves the comparison. -/
theorem reverse_difference (hk : 1 ≤ k) (a b c : Weight t k) (hb : b.IsMinuscule)
    (v : t.verlinde k b a c = 1) (w : t.verlinde k b c a = 1)
    (hr : Nonempty (Retract c.integrableModule (a.integrableModule ⊗ b.integrableModule)) →
      ∃ u : a.integrableModule ⟶ c.integrableModule ⊗ b.integrableModule, u ≠ 0)
    {m : ℕ} (f : Fin m → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (hz : probeDifference hk a b f (closedLabel c) = 0)
    {l : ℕ} (g : Fin l → Weight t (k+1))
    (d : c.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (g i).closedModule hk) :
    probeDifference hk c b g (closedLabel a) = 0 := by
  obtain ⟨u,hu⟩ := hr (retract_of_probeDifference hk a b f e c (v ▸ one_ne_zero) hz)
  apply (probeDifference_ratio hk c b g d hb a w (occurs_of_nonzero hk c b g d a u hu)).mpr
  rw [mul_comm, ← ratio_of_probeDifference hk a b f e hb c v hz, mul_comm]

end DynkinType

namespace TypeC
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "V" => exterior hn hk 1
local notation "L" => Weight (T) k
local notation "W" => Weight (T) (k+1)

theorem vector_support (a : L) {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W) (hx : probeDifference hk a (V) f x ≠ 0) :
    ∃ j : Fin n, x.degree = a.degree + eps j ∨ x.degree = a.degree + (-eps j) := by
  have h : ∃ j, x.degree = a.degree + step j := by
    rcases probeDifference_support hk a (V) f x hx with ⟨i,rfl⟩ | ⟨c,rfl,hc⟩
    · exact vector_summand hn hk a _ _ (closed_inclusion_ne_zero hk a (V) f e i)
    rw [vector_verlinde hn hk] at hc
    by_contra he
    exact hc (ite_eq_right he)
  obtain ⟨⟨_ | _,j⟩,hj⟩ := h
  · exact ⟨j,Or.inr hj⟩
  · exact ⟨j,Or.inl hj⟩

theorem negative_interior (a : L) (y : W) (j : Fin n)
    (he : y.degree = a.degree + (-eps j)) :
    ∃ c : L, closedLabel c = y ∧ c.val j < a.val j ∧ a.degree = c.degree + eps j := by
  have h : a.degree = y.degree + eps j := by rw [he, neg_add_cancel_right]
  have lt : y.val j < a.val j := by
    have e := congrFun h j
    simp [Weight.degree, eps] at e
    omega
  let z : Fin n := ⟨0,by omega⟩
  have p := position_shift y.val a.val j h z
  have h0 (i : Fin n) : z ≤ i := Nat.zero_le i.val
  simp only [position_eq, h0, Finset.filter_true] at p
  have ha : ∑ i : Fin n, a.val i ≤ k := by simpa [level,comark] using a.property
  have hy : (T).level y.val ≤ k := by
    have hy' : ∑ i : Fin n, y.val i ≤ k :=
      (Nat.le_of_add_le_add_right ((Nat.le_add_right _ _).trans p.ge)).trans ha
    simpa [level,comark] using hy'
  exact ⟨⟨y.val,hy⟩,rfl,lt,h⟩

def PositiveStep (a : L) (j : Fin n) : Prop :=
  ∀ {m : ℕ} (f : Fin m → W)
    (_ : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W), x.degree = a.degree + eps j → probeDifference hk a (V) f x = 0

theorem negative_step (a : L) (j : Fin n)
    (ih : ∀ c : L, c.val j < a.val j → PositiveStep hn hk c j)
    {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (y : W) (he : y.degree = a.degree + (-eps j)) : probeDifference hk a (V) f y = 0 := by
  obtain ⟨c,rfl,lt,hc⟩ := negative_interior hn a y j he
  obtain ⟨_,g,⟨d⟩⟩ := Weight.tensor_decomposition_closed hk c (V)
    (Nat.add_le_add c.property (exterior_level hn 1))
  exact reverse_difference hk c (V) a (vector_minuscule hn hk)
    ((vector_verlinde hn hk c a).trans (ite_eq_left ⟨(true,j),hc⟩))
    ((vector_verlinde hn hk a c).trans (ite_eq_left ⟨(false,j),he⟩))
    (reverse_vector hn hk c a) g d (ih c lt g d (closedLabel a) hc) f e

theorem positive_step (a : L) (j : Fin n) : PositiveStep hn hk a j := by
  induction a using WellFounded.induction (measure (fun b : L => b.val j)).wf with
  | h a ih =>
    intro m f e x hx
    refine isolate_probe hk a (V) f e (exterior_character hn hk 1 (by omega)) x
      (kernel_probe hn hk (-1 / letter hn k a.val j))
      ((kernel_shift hn k a x.val j j (Or.inl hx)).mpr rfl) ?_
    intro y hy h
    obtain ⟨i,hi⟩ := vector_support hn hk a f e y hy
    obtain rfl := (kernel_shift hn k a y.val j i hi).mp h
    rcases hi with hi|hi
    · exact Weight.degree_injective (hi.trans hx.symm)
    · exact (hy (negative_step hn hk a j ih f e y hi)).elim

theorem vector_difference (a : L) {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W) : probeDifference hk a (V) f x = 0 := by
  by_contra hx
  obtain ⟨j,hj|hj⟩ := vector_support hn hk a f e x hx
  · exact hx (positive_step hn hk a j f e x hj)
  · exact hx (negative_step hn hk a j (fun c _ => positive_step hn hk c j) f e x hj)

end TypeC
end CatLib.WZW
