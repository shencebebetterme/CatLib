/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/ErasingStrand and
Lemmas/ConfigurationSpace/SplitSequence.
-/
module

public import CatLib.BraidGroup.Configuration.Pure
public import CatLib.BraidGroup.Configuration.FibreSequence
public import CatLib.BraidGroup.Configuration.PuncturedPlaneFree

@[expose] public section

/-! # The split exact sequence given by forgetting the last strand -/

open Function Equiv MulOpposite

namespace CatLib.PlaneConfiguration

noncomputable section

/-- A based left inverse induces a left inverse on fundamental groups. -/
lemma mapOfEq_leftInverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X,Y)) (g : C(Y,X)) (hf : f x = y) (hg : g y = x)
    (h : LeftInverse g f) :
    LeftInverse (FundamentalGroup.mapOfEq g hg) (FundamentalGroup.mapOfEq f hf) := by
  intro a
  induction a using loop_induction with
  | mk p =>
    rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
    exact CategoryTheory.End.ext (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => h (p t))))

lemma mapOfEq_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    Bijective (FundamentalGroup.mapOfEq (e : C(X,Y)) h) := by
  have h' : e.symm y = x := by rw [← h,e.symm_apply_apply]
  have a := mapOfEq_leftInverse (x := x) (y := y) (e : C(X,Y)) (e.symm : C(Y,X)) h h' (fun z => e.symm_apply_apply z)
  have b := mapOfEq_leftInverse (x := y) (y := x) (e.symm : C(Y,X)) (e : C(X,Y)) h' h (fun z => e.apply_symm_apply z)
  exact ⟨a.injective,b.surjective⟩

/-- The first points of `1, …, n + 1`. -/
theorem initMap_orderedBase (n : ℕ) : initMap n ((origin (n + 1)).val) = (origin n).val :=
  rfl

/-- The point `n + 1` of the fibre over `1, …, n`. -/
def lastPoint (n : ℕ) : Fibre ((origin n).val) :=
  ⟨(n : ℂ) + 1, fun k h => k.isLt.ne' (Nat.cast_injective (add_right_cancel h))⟩

/-- The point `n + 1` makes `1, …, n` into `1, …, n + 1`. -/
theorem insertLast_lastPoint (n : ℕ) :
    insertLast ((origin n).val) (lastPoint n) = (origin (n + 1)).val := by
  refine Subtype.ext (funext fun k => ?_)
  induction k using Fin.lastCases with
  | last => exact Fin.snoc_last (α := fun _ => ℂ) _ _
  | cast k => exact Fin.snoc_castSucc (α := fun _ => ℂ) _ _ _

/-- Forgetting the last point, on fundamental groups. -/
noncomputable def eraseLast (n : ℕ) : FundamentalGroup (Ordered (n + 1)) ((origin (n + 1)).val) →*
    FundamentalGroup (Ordered n) ((origin n).val) :=
  FundamentalGroup.mapOfEq (initMap n) (initMap_orderedBase n)

/-- The loops of the last point, on fundamental groups. -/
noncomputable def fibreLoops (n : ℕ) : FundamentalGroup (Fibre ((origin n).val)) (lastPoint n) →*
    FundamentalGroup (Ordered (n + 1)) ((origin (n + 1)).val) :=
  FundamentalGroup.mapOfEq (insertLast ((origin n).val)) (insertLast_lastPoint n)

/-- A group homomorphism induced by a map with a given value at the base point is the one induced
at that value, up to the identification of the values. -/
theorem mapOfEq_eq_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : X) : FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  ext1 p
  rw [FundamentalGroup.mapOfEq_apply]
  exact CategoryTheory.End.ext (Path.Homotopic.Quotient.cast_rfl_rfl _)

/-- The loops of the last point inject. -/
theorem fibreLoops_injective (n : ℕ) : Function.Injective (fibreLoops n) := by
  have h := map_insertLast_injective ((origin n).val) (lastPoint n)
  rw [← mapOfEq_eq_map] at h
  have key : ∀ {y : Ordered (n + 1)} (e : insertLast ((origin n).val) (lastPoint n) = y),
      Function.Injective (FundamentalGroup.mapOfEq (insertLast ((origin n).val)) e) := by
    rintro y rfl
    exact h
  exact key (insertLast_lastPoint n)

/-- The kernel of forgetting the last point consists of the loops of the last point. -/
theorem ker_eraseLast (n : ℕ) : (eraseLast n).ker = (fibreLoops n).range := by
  refine le_antisymm (fun p hp => ?_) ?_
  · have key : ∀ {y : Ordered (n + 1)} (e : insertLast ((origin n).val) (lastPoint n) = y) {z : Ordered n}
        (e' : initMap n y = z) (p : FundamentalGroup (Ordered (n + 1)) y),
        FundamentalGroup.mapOfEq (initMap n) e' p = 1 →
          p ∈ (FundamentalGroup.mapOfEq (insertLast ((origin n).val)) e).range := by
      rintro y rfl z rfl p hp
      rw [mapOfEq_eq_map] at hp ⊢
      exact mem_range_of_map_init_eq_one _ _ p hp
    exact key (insertLast_lastPoint n) (initMap_orderedBase n) p hp
  · rintro _ ⟨p, rfl⟩
    induction p using loop_induction with
    | mk γ =>
      refine (congrArg (eraseLast n) (FundamentalGroup.mapOfEq_apply _ _ _)).trans
        ((FundamentalGroup.mapOfEq_apply _ _ _).trans ?_)
      apply CategoryTheory.End.ext
      refine Eq.trans (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_)))
        (Path.Homotopic.Quotient.mk_refl ((origin n).val))
      exact initMap_insertLast _ (γ t)

/-- The fibre over `1, …, n` is the plane without `0, …, n - 1`, moved by one. -/
noncomputable def fibreHomeomorph (n : ℕ) : Fibre ((origin n).val) ≃ₜ PuncturedPlane.Points n where
  toFun w := ⟨w.1 - 1, fun k hk h => w.2 ⟨k, hk⟩ (eq_add_of_sub_eq h)⟩
  invFun z := ⟨z.1 + 1, fun k h => z.2 k k.isLt (add_right_cancel h)⟩
  left_inv _ := Subtype.ext (sub_add_cancel _ _)
  right_inv _ := Subtype.ext (add_sub_cancel_right _ _)
  continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtype_val.add continuous_const).subtype_mk _

/-- The fundamental group of the plane without `1, …, n` at `n + 1` is free of rank `n`. -/
theorem exists_fibre_mulEquiv_freeGroup (n : ℕ) :
    Nonempty (FundamentalGroup (Fibre ((origin n).val)) (lastPoint n) ≃* FreeGroup (Fin n)) := by
  obtain ⟨e⟩ := PuncturedPlane.exists_mulEquiv_freeGroup (fibreHomeomorph n (lastPoint n))
    (le_of_eq (by simp [fibreHomeomorph, lastPoint]))
  exact ⟨(MulEquiv.ofBijective _
    (mapOfEq_homeomorph (fibreHomeomorph n) (rfl : fibreHomeomorph n (lastPoint n) = _))).trans e⟩

/-- A point to the right of `m` points: `m + 1`, pushed to the right by as much as their real
parts exceed `m`. -/
def rightPoint {m : ℕ} (z : Fin m → ℂ) : ℂ :=
  ((m + 1 + ∑ i, max ((z i).re - m) 0 : ℝ) : ℂ)

theorem re_lt_rightPoint {m : ℕ} (z : Fin m → ℂ) (i : Fin m) :
    (z i).re < (rightPoint z).re := by
  rw [rightPoint, Complex.ofReal_re]
  have h := Finset.single_le_sum (f := fun i => max ((z i).re - m) 0)
    (fun i _ => le_max_right _ _) (Finset.mem_univ i)
  linarith [le_max_left ((z i).re - m) 0]

/-- A section adjoining a point to the right of the moving configuration. -/
def adjoinRight (n : ℕ) : C(Ordered n,Ordered (n+1)) where
  toFun x := snoc x (rightPoint x.val) fun k h =>
    (re_lt_rightPoint x.val k).ne (congrArg Complex.re h.symm)
  continuous_toFun := continuous_snoc continuous_id
    (Complex.continuous_ofReal.comp (continuous_const.add (continuous_finsetSum _
      fun i _ => ((Complex.continuous_re.comp
        ((continuous_apply i).comp continuous_subtype_val)).sub continuous_const).max
          continuous_const))) _

theorem adjoinRight_origin (n : ℕ) :
    adjoinRight n (origin n).val = (origin (n+1)).val := by
  have h : rightPoint (origin n).val.val = (lastPoint n).val := by
    have hz : ∀ i : Fin n, max (((origin n).val.val i).re - n) 0 = 0 := fun i => by
      apply max_eq_right
      have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      simpa [origin,ordered,base] using sub_nonpos.mpr hi
    rw [rightPoint, Finset.sum_eq_zero fun i _ => hz i]
    simp [lastPoint]
  refine Eq.trans ?_ (insertLast_lastPoint n)
  exact Subtype.ext (congrArg (fun z => (Fin.snoc (origin n).val.val z : Fin (n+1) → ℂ)) h)

def eraseStrand (n : ℕ) : PureLoops (n+1) →* PureLoops n := MonoidHom.op (eraseLast n)

def adjoinStrand (n : ℕ) : PureLoops n →* PureLoops (n+1) :=
  MonoidHom.op (FundamentalGroup.mapOfEq (adjoinRight n) (adjoinRight_origin n))

def fibreHom (n : ℕ) :
    (FundamentalGroup (Fibre (origin n).val) (lastPoint n))ᵐᵒᵖ →* PureLoops (n+1) :=
  MonoidHom.op (fibreLoops n)

@[simp] theorem erase_adjoin (n : ℕ) (a : PureLoops n) :
    eraseStrand n (adjoinStrand n a) = a :=
  unop_injective (mapOfEq_leftInverse (adjoinRight n) (initMap n)
    (adjoinRight_origin n) (initMap_orderedBase n)
    (fun _ => Subtype.ext (Fin.init_snoc (α := fun _ => ℂ) _ _)) a.unop)

theorem fibreHom_injective (n : ℕ) : Injective (fibreHom n) :=
  fun _ _ h => unop_injective (fibreLoops_injective n (congrArg unop h))

theorem ker_eraseStrand (n : ℕ) : (eraseStrand n).ker = (fibreHom n).range := by
  ext x
  have key : x ∈ (eraseStrand n).ker ↔ x.unop ∈ (eraseLast n).ker :=
    MonoidHom.mem_ker.trans ((unop_eq_one_iff _).symm.trans Iff.rfl)
  rw [key,ker_eraseLast]
  exact ⟨fun ⟨p,hp⟩ => ⟨op p,unop_injective hp⟩,fun ⟨p,hp⟩ => ⟨unop p,congrArg unop hp⟩⟩

theorem free_kernel (n : ℕ) : Nonempty (FreeGroup (Fin n) ≃* (eraseStrand n).ker) := by
  obtain ⟨e⟩ := exists_fibre_mulEquiv_freeGroup n
  exact ⟨(e.symm.trans ((MulEquiv.inv' _).trans
    (MonoidHom.ofInjective (fibreHom_injective n)))).trans
      (MulEquiv.subgroupCongr (ker_eraseStrand n).symm)⟩

end
end CatLib.PlaneConfiguration
