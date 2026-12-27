/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Dehornoy/Proofs/BiOrderable.
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Permutation
public import CatLib.CategoryTheory.Monoidal.Braid.Juxtaposition
public import Mathlib.Algebra.Order.Group.Synonym
public import Mathlib.Algebra.Order.Group.Int

/-! # Bi-invariant orders on Artin braids

The two-strand writhe identifies the group with the integers. For three
or more strands a half twist exchanges two adjacent generators, reversing
their order after right translation in any left-invariant strict order.
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid

/-- The writhe classifies two-strand braids. -/
def writheEquiv : GroupOn 2 ≃* Multiplicative ℤ where
  toFun := writhe 2
  invFun n := generator 2 0 ^ n.toAdd
  map_mul' := map_mul _
  left_inv x := by
    dsimp only
    induction x using induction with
    | one => simp
    | gen i =>
      have e : i = 0 := Fin.ext (by omega)
      simp [e, writhe_generator]
    | mul a b ha hb => rw [map_mul, toAdd_mul, zpow_add, ha, hb]
    | inv a ha => rw [map_inv, toAdd_inv, zpow_neg, ha]
  right_inv n := by
    rw [map_zpow, writhe_generator, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

theorem exists_biInvariant_two :
    ∃ lt : GroupOn 2 → GroupOn 2 → Prop, IsStrictTotalOrder (GroupOn 2) lt ∧
      (∀ f g h, lt g h → lt (f * g) (f * h)) ∧ ∀ f g h, lt g h → lt (g * f) (h * f) := by
  refine ⟨fun x y => writheEquiv x < writheEquiv y, ?_, ?_, ?_⟩
  · exact {
      trichotomous := fun _ _ ha hb => writheEquiv.injective (le_antisymm (le_of_not_gt hb) (le_of_not_gt ha))
      irrefl := fun _ => lt_irrefl _
      trans := fun _ _ _ => lt_trans }
  · intro f g h e
    simpa only [map_mul] using mul_lt_mul_right e (writheEquiv f)
  · intro f g h e
    simpa only [map_mul] using mul_lt_mul_left e (writheEquiv f)

variable {n : ℕ} {i j : Fin (n-1)}

/-- The half twist on three successive strands exchanges the two adjacent generators. -/
theorem halfTwist_exchange (h : i.val + 1 = j.val) :
    let a := generator n i
    let b := generator n j
    let d := a * b * a
    d * a = b * d ∧ d * b = a * d := by
  have e := adjacent_braid n i.val (by omega)
  rw [h, adjacent_eq i, adjacent_eq j] at e
  dsimp only
  constructor
  · calc
      _ = (generator n j * generator n i * generator n j) * generator n i :=
        congrArg (· * generator n i) e
      _ = _ := by simp [mul_assoc]
  · calc
      _ = generator n i * (generator n j * generator n i * generator n j) := by simp [mul_assoc]
      _ = _ := congrArg (generator n i * ·) e.symm

/-- A nontrivial element conjugate to its inverse, with distinctness
detected on endpoints alone. -/
theorem halfTwist_conjugate (h : i.val + 1 = j.val) :
    let a := generator n i
    let b := generator n j
    let d := a * b * a
    d * (a * b⁻¹) * d⁻¹ = b * a⁻¹ ∧ a * b⁻¹ ≠ b * a⁻¹ := by
  let a := generator n i
  let b := generator n j
  let d := a * b * a
  obtain ⟨ha, hb⟩ := halfTwist_exchange h
  change d * a = b * d at ha
  change d * b = a * d at hb
  change d * (a * b⁻¹) * d⁻¹ = b * a⁻¹ ∧ a * b⁻¹ ≠ b * a⁻¹
  constructor
  · rw [← mul_assoc, ha, mul_assoc, mul_assoc, ← mul_inv_rev, hb, mul_inv_rev]
    simp
  intro eq
  let x : Fin n := ⟨i, by omega⟩
  let y : Fin n := ⟨j, by omega⟩
  let z : Fin n := ⟨j.val+1, by omega⟩
  have xy : x ≠ y := by simp [x,y]; omega
  have xz : x ≠ z := by simp [x,z]; omega
  have yz : y ≠ z := by simp [y,z]
  have pa : endpointPerm n a = Equiv.swap x y := by
    simp [a,endpointPerm,AdjacentRelations.transposition,x,y,show j.val < n by omega,h]
  have pb : endpointPerm n b = Equiv.swap y z := by
    simp [b,endpointPerm,AdjacentRelations.transposition,y,z,show j.val+1 < n by omega]
  have e := congrArg (fun g => endpointPerm n g x) eq
  simp [pa,pb,Equiv.swap_apply_of_ne_of_ne xy xz,yz] at e

/-- No left-invariant strict total order on at least three strands is
invariant under right multiplication. -/
theorem not_right_invariant (hn : 3 ≤ n) (lt : GroupOn n → GroupOn n → Prop)
    [IsStrictTotalOrder (GroupOn n) lt]
    (hl : ∀ f g h, lt g h → lt (f * g) (f * h)) :
    ∃ a b d, lt a b ∧ ¬lt (a * d) (b * d) := by
  let i : Fin (n-1) := ⟨0, by omega⟩
  let j : Fin (n-1) := ⟨1, by omega⟩
  let a := generator n i
  let b := generator n j
  let d := a * b * a
  have h : i.val + 1 = j.val := rfl
  have ne : a * b⁻¹ ≠ b * a⁻¹ := (halfTwist_conjugate h).2
  obtain ⟨ha,hb⟩ := halfTwist_exchange h
  change d * a = b * d at ha
  change d * b = a * d at hb
  rcases trichotomous_of lt a b with e|e|e
  · refine ⟨a,b,d,e,fun f => ?_⟩
    have p := hl d a b e
    rw [ha,hb] at p
    exact (Std.Irrefl.irrefl (r := lt) _) (IsTrans.trans _ _ _ f p)
  · exact (ne (by rw [e])).elim
  · refine ⟨b,a,d,e,fun f => ?_⟩
    have p := hl d b a e
    rw [ha,hb] at p
    exact (Std.Irrefl.irrefl (r := lt) _) (IsTrans.trans _ _ _ f p)

end CatLib.ArtinBraid
