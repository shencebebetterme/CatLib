/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:20:44 +08:00
-/
module

public import CatLib.Classification.OrbitSizes
public import CatLib.NumberTheory.GaloisPower
public import CatLib.NumberTheory.PrimitiveRootCount
public import Mathlib.Data.Sym.Sym2

/-! # Simultaneous Galois orbits of unordered pairs of primitive fifth roots

There are three cases. Equal roots give an orbit of size four. A root
and its inverse give an orbit of size two. All remaining pairs give
one orbit of size four. A common exponent and the exchange of the two
entries have both been accounted for.
-/

@[expose] public section
noncomputable section
namespace CatLib.FifthRootPairs
set_option maxHeartbeats 650000

abbrev Root := {z : ℂ // IsPrimitiveRoot z 5}

def conjugate (σ : ℂ ≃+* ℂ) (z : Root) : Root :=
  ⟨σ z.val,z.property.map_of_injective σ.injective⟩

def Related (x y : Sym2 Root) : Prop :=
  ∃ σ, x = Sym2.map (conjugate σ) y

/-- The classes numbered zero, one and two are respectively equal,
reciprocal, and neither. -/
def kind : Sym2 Root → Fin 3 :=
  Sym2.lift ⟨fun x y => if x.val = y.val then 0 else if x.val * y.val = 1 then 1 else 2,
    fun x y => by simp only [eq_comm (a := x.val) (b := y.val),mul_comm x.val y.val]⟩

private def code : Sym2 (Fin 4) → Fin 3 :=
  Sym2.lift ⟨fun i j => if i = j then 0 else if i.val + j.val = 3 then 1 else 2,
    fun i j => by decide +revert⟩

private def power (k : Fin 5) (i : Fin 4) : Fin 4 :=
  Fin.ofNat 4 (((i.val+1) * k.val % 5) - 1)

private theorem powers (x y : Sym2 (Fin 4)) :
    code x = code y ↔ ∃ k : Fin 5, Nat.Coprime 5 k.val ∧ x = Sym2.map (power k) y := by
  induction x, y using Sym2.inductionOn₂ with
  | _ i j a b => decide +revert +kernel

private theorem sizes : OrbitSizes (fun x y => code x = code y) {4,2,4} := by
  have surj : Function.Surjective code := by unfold Function.Surjective; decide +kernel
  apply Eq.mp (congrArg (OrbitSizes _) ?_) (OrbitSizes.of_key code surj (fun _ _ => Iff.rfl))
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

variable {z : ℂ} (h : IsPrimitiveRoot z 5)

private def coordinates : Fin 4 ≃ Root := by
  have c : Nat.card Root = 4 := (Complex.natCard_isPrimitiveRoot 5).trans (by decide)
  let := Nat.finite_of_card_ne_zero (c.trans_ne (by decide : 4 ≠ 0))
  have cop : ∀ i : Fin 4, Nat.Coprime (i.val+1) 5 := by decide
  let f (i : Fin 4) : Root := ⟨z ^ (i.val+1),h.pow_of_coprime _ (cop i)⟩
  refine Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨?_,(Nat.card_fin 4).trans c.symm⟩)
  intro i j e
  exact Fin.ext (Nat.succ.inj (h.pow_inj (i := i.val+1) (j := j.val+1)
    (by omega) (by omega) (congrArg Subtype.val e)))

private def pairs : Sym2 (Fin 4) ≃ Sym2 Root where
  toFun := Sym2.map (coordinates h)
  invFun := Sym2.map (coordinates h).symm
  left_inv x := by induction x using Sym2.inductionOn; simp
  right_inv x := by induction x using Sym2.inductionOn; simp

private theorem kind_pairs (x : Sym2 (Fin 4)) : kind (pairs h x) = code x := by
  induction x using Sym2.inductionOn with
  | _ i j =>
    have d : (coordinates h i).val = (coordinates h j).val ↔ i = j :=
      Subtype.val_injective.eq_iff.trans (coordinates h).injective.eq_iff
    have r : (coordinates h i).val * (coordinates h j).val = 1 ↔ i.val + j.val = 3 := by
      change z ^ (i.val+1) * z ^ (j.val+1) = 1 ↔ _
      rw [← pow_add,h.pow_eq_one_iff_dvd]
      omega
    change (if (coordinates h i).val = (coordinates h j).val then _ else
      if (coordinates h i).val * (coordinates h j).val = 1 then _ else _) = _
    simp only [d,r,code,Sym2.lift_mk]

private theorem action (σ : ℂ ≃+* ℂ) {k : Fin 5} (c : Nat.Coprime 5 k.val)
    (a : ∀ x : ℂ, x ^ 5 = 1 → σ x = x ^ k.val) (p : Sym2 (Fin 4)) :
    Sym2.map (conjugate σ) (pairs h p) = pairs h (Sym2.map (power k) p) := by
  have m : ∀ (k : Fin 5), Nat.Coprime 5 k.val → ∀ i : Fin 4,
      (i.val+1)*k.val ≡ (power k i).val+1 [MOD 5] := by decide +kernel
  have b (i : Fin 4) : conjugate σ (coordinates h i) = coordinates h (power k i) := by
    apply Subtype.ext
    change σ (z ^ (i.val+1)) = z ^ ((power k i).val+1)
    rw [map_pow,a _ h.pow_eq_one,← pow_mul,Nat.mul_comm]
    exact pow_eq_pow_of_modEq (m k c i) h.pow_eq_one
  induction p using Sym2.inductionOn with
  | _ i j => exact congrArg₂ Sym2.mk (b i) (b j)

private theorem related_pairs (x y : Sym2 (Fin 4)) :
    Related (pairs h x) (pairs h y) ↔ code x = code y := by
  rw [powers]
  constructor
  · rintro ⟨σ,e⟩
    obtain ⟨k,c,a⟩ := CyclotomicProjection.automorphism_power 5 σ
    exact ⟨k,c,(pairs h).injective (e.trans (action h σ c a y))⟩
  · rintro ⟨k,c,rfl⟩
    obtain ⟨σ,a⟩ := CyclotomicProjection.power_automorphism (by decide : 0 < 5) c
    exact ⟨σ.toRingEquiv,(action h σ.toRingEquiv c a y).symm⟩

theorem related_iff (x y : Sym2 Root) : Related x y ↔ kind x = kind y := by
  have e := Complex.isPrimitiveRoot_exp 5 (by decide)
  obtain ⟨x,rfl⟩ := (pairs e).surjective x
  obtain ⟨y,rfl⟩ := (pairs e).surjective y
  rw [related_pairs,kind_pairs,kind_pairs]

theorem orbit_sizes : OrbitSizes Related {4,2,4} := by
  have e := Complex.isPrimitiveRoot_exp 5 (by decide)
  apply OrbitSizes.congr (pairs e).symm _ sizes
  intro x y
  rw [← related_pairs e,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end CatLib.FifthRootPairs
