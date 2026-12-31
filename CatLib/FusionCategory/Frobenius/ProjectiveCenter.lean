/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:26:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CommonOpen
public import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Reducing a point of a finite cover on a projective chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {B R I L : Type} [CommRing B] [CommRing R] [Field L]
    {e : B →+* R} {f : I → Rˣ} {D S : Subring R}

namespace Center

theorem best [Nonempty I] [Finite I] (a : I → I → L)
    (eq : ∀ i j k, a i j * a j k = a i k) (id : ∀ i, a i i = 1)
    (W : ValuationSubring L) : ∃ i, ∀ j, a i j ∈ W := by
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ i, ∀ j ∈ s, a i j ∈ W by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary I,by simp⟩
  | @insert k s _ ih =>
    obtain ⟨i,h⟩ := ih
    rcases W.mem_or_inv_mem (a i k) with t|t
    · refine ⟨i,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|g
      · exact t
      exact h j g
    have inv : (a i k)⁻¹ = a k i := (eq_inv_of_mul_eq_one_left (by rw [eq,id])).symm
    rw [inv] at t
    refine ⟨k,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|g
    · rw [id]; exact W.one_mem
    rw [← eq k i j]
    exact W.toSubring.mul_mem t (h j g)

def bounded (ψ : D →+* L) (W : ValuationSubring L) : Subring R :=
  (W.toSubring.comap ψ).map D.subtype

theorem iff {ψ : D →+* L} {W : ValuationSubring L} (x : D) :
    x.val ∈ bounded ψ W ↔ ψ x ∈ W := by
  constructor
  · rintro ⟨y,h,e⟩
    have t : y = x := Subtype.ext e
    exact t ▸ (show ψ y ∈ W from h)
  exact fun h => ⟨x,h,rfl⟩

theorem integral (ψ : D →+* L) (W : ValuationSubring L)
    (sub : S ≤ D) (le : S ≤ bounded ψ W) (x : D) (h : IsIntegral S x.val) :
    ψ x ∈ W := by
  let l := Subring.inclusion sub
  have h' : l.IsIntegralElem x := RingHom.IsIntegralElem.of_map
    (g := D.subtype) (fun _ _ eq => Subtype.ext eq) h
  let u := (ψ.comp l).codRestrict W.toSubring (fun y =>
    (iff (ψ := ψ) (W := W) (l y)).mp (le y.property))
  have t : (W.subtype.comp u).IsIntegralElem (ψ x) := h'.map ψ
  have v : IsIntegral W (ψ x) := t.of_comp
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral v
  exact hy ▸ y.property

theorem select [Nonempty I] [Finite I] (ψ : D →+* L) (W : ValuationSubring L)
    (sub : openBase e f ≤ D) (sc : ∀ b, e b ∈ bounded ψ W) :
    ∃ i, baseRing e f i ≤ bounded ψ W := by
  let u (i j : I) : D := ⟨_,sub (base_open e f i (base_ratio e f i j))⟩
  have t (i j k : I) : u i j * u j k = u i k := Subtype.ext (by
    change ((f i)⁻¹).val * (f j).val * (((f j)⁻¹).val * (f k).val) = _
    rw [mul_assoc,← mul_assoc (f j).val,Units.mul_inv,one_mul])
  have eq (i j k : I) : ψ (u i j) * ψ (u j k) = ψ (u i k) := by rw [← map_mul,t]
  have id (i : I) : ψ (u i i) = 1 := by
    rw [show u i i = 1 from Subtype.ext (Units.inv_mul _),map_one]
  obtain ⟨i,h⟩ := best (fun i j => ψ (u i j)) eq id W
  exact ⟨i,base_le sc fun j => (iff (u i j)).mpr (h j)⟩

theorem point [Nonempty I] [Finite I] [IsLocalRing B]
    (p : ℕ) (nu : ¬ IsUnit (p:B)) (ψ : D →+* L)
    (sub : openBase e f ≤ D) (A : I → Subring R)
    (base : ∀ i, baseRing e f i ≤ A i) (le : ∀ i, A i ≤ D)
    (int : ∀ i, ∀ x ∈ A i, IsIntegral (baseRing e f i) x) :
    ∃ i, ∃ (E : Type) (_ : Field E) (ξ : A i →+* E), (p:E) = 0 ∧
      ∀ x y, ψ (Subring.inclusion (le i) x) = ψ (Subring.inclusion (le i) y) → ξ x = ξ y := by
  let j := Classical.arbitrary I
  let l := e.codRestrict D (fun b => sub (base_open e f j (base_scalar e f j b)))
  obtain ⟨W,h,u⟩ := IsLocalRing.exists_factor_valuationRing (ψ.comp l)
  have sc (b : B) : e b ∈ bounded ψ W := (iff (l b)).mpr (h b)
  obtain ⟨i,t⟩ := select ψ W sub sc
  let inc := Subring.inclusion (le i)
  let q := (ψ.comp inc).codRestrict W.toSubring
    (fun x => integral ψ W ((base i).trans (le i)) t (inc x) (int i _ x.property))
  refine ⟨i,IsLocalRing.ResidueField W,inferInstance,(IsLocalRing.residue W).comp q,?_,?_⟩
  · rw [← map_natCast (IsLocalRing.residue W),IsLocalRing.residue_eq_zero_iff]
    change ¬ IsUnit (p:W)
    intro unit
    apply nu
    apply IsUnit.of_map ((ψ.comp l).codRestrict W.toSubring h)
    rw [map_natCast]; exact unit
  exact fun _ _ e => congrArg (IsLocalRing.residue W) (Subtype.ext e)

end Center

end CatLib.Frobenius.External.Companion.Specialization
