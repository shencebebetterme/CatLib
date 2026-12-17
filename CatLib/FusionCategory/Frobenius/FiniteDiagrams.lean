/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:38:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ValuedUltrapower
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Finset

/-! # Finite diagrams of valued field extensions

A finite list of elements records their valuation-ring membership,
constants from the base, and sums and products of pairs on the list.
Realizability of all finite lists is equivalent to a valued embedding
over the base into an ultrapower.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ValuedDescent
open Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {K E L : Type*} [Field K] [Field E] [Field L]
    {V : ValuationSubring K} {W : ValuationSubring E} {R : ValuationSubring L}
    {e : K →+* E} {f : E →+* L}

def Matches (e : K →+* E) (V : ValuationSubring K) (W : ValuationSubring E)
    (s : Finset E) (p : E → K) : Prop :=
  ∀ x ∈ s, (∀ c : K, e c = x → p x = c) ∧ (p x ∈ V ↔ x ∈ W) ∧
    ∀ y ∈ s, p (x + y) = p x + p y ∧ p (x * y) = p x * p y

def Realizable (e : K →+* E) (V : ValuationSubring K) (W : ValuationSubring E) : Prop :=
  ∀ s : Finset E, ∃ p, Matches e V W s p

theorem Realizable.trans (h : Realizable e V W) (h' : Realizable f W R) :
    Realizable (f.comp e) V R := by
  intro s
  obtain ⟨q, hq⟩ := h' s
  obtain ⟨p, hp⟩ := h (s.image q)
  have he (x) (hx : x ∈ s) := hp (q x) (Finset.mem_image_of_mem q hx)
  refine ⟨p ∘ q, fun x hx => ⟨fun c hc => (he x hx).1 c ((hq x hx).1 (e c) hc).symm,
    (he x hx).2.1.trans (hq x hx).2.1, fun y hy => ?_⟩⟩
  obtain ⟨ha, hm⟩ := (hq x hx).2.2 _ hy
  simpa only [Function.comp_apply, ha, hm] using (he x hx).2.2 _ (Finset.mem_image_of_mem q hy)

def large (E : Type*) : Ultrafilter (Finset E) := Ultrafilter.of atTop

omit [Field E] in
theorem in_large (x : E) : ∀ᶠ s in (large E : Filter (Finset E)), x ∈ s := by
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le atTop)
  exact (eventually_ge_atTop ({x} : Finset E)).mono fun _ hs => hs (by simp)

theorem Realizable.embed (h : Realizable e V W) :
    ∃ φ : E →+* Ultra (large E) K, φ.comp e = base (large E) ∧
      ∀ x, φ x ∈ ring (large E) V ↔ x ∈ W := by
  choose p hp using h
  let a (x : E) := quotient (large E) (fun s => p s x)
  have ha (c : K) : a (e c) = base (large E) c :=
    (quotient_eq _).mpr ((in_large _).mono fun s hs => (hp s _ hs).1 c rfl)
  let φ : E →+* Ultra (large E) K :=
    { toFun := a
      map_zero' := by simpa using ha 0
      map_one' := by simpa using ha 1
      map_add' := fun x y => (quotient_eq _).mpr (((in_large x).and (in_large y)).mono
        fun s hs => ((hp s x hs.1).2.2 y hs.2).1)
      map_mul' := fun x y => (quotient_eq _).mpr (((in_large x).and (in_large y)).mono
        fun s hs => ((hp s x hs.1).2.2 y hs.2).2) }
  refine ⟨φ, RingHom.ext ha, fun x => ?_⟩
  change (∀ᶠ s in (large E : Filter (Finset E)), p s x ∈ V) ↔ x ∈ W
  exact ⟨fun hx => by
    obtain ⟨s, hs, hmem⟩ := ((in_large x).and hx).exists
    exact (hp s x hs).2.1.mp hmem,
    fun hx => (in_large x).mono fun s hs => (hp s x hs).2.1.mpr hx⟩

theorem of_embed {ι : Type*} (U : Ultrafilter ι) (φ : E →+* Ultra U K)
    (hφ : φ.comp e = base U) (hw : ∀ x, φ x ∈ ring U V ↔ x ∈ W) :
    Realizable e V W := by
  choose r hr using fun x => surj U (φ x)
  have hv (x) : ∀ᶠ i in U, r x i ∈ V ↔ x ∈ W := by
    have h := hw x
    rw [← hr x, quotient_mem] at h
    by_cases hx : x ∈ W
    · exact (h.mpr hx).mono fun i hi => iff_of_true hi hx
    · exact (Ultrafilter.eventually_not.mpr (mt h.mp hx)).mono fun i hi => iff_of_false hi hx
  have hc (x) : ∀ᶠ i in U, ∀ c, e c = x → r x i = c := by
    by_cases h : ∃ c, e c = x
    · obtain ⟨c, rfl⟩ := h
      have he : quotient U (r (e c)) = quotient U (fun _ => c) :=
        (hr _).trans (DFunLike.congr_fun hφ c)
      exact ((quotient_eq _).mp he).mono fun i hi t ht => hi.trans (e.injective ht).symm
    · exact Eventually.of_forall fun _ c he => (h ⟨c, he⟩).elim
  have hm (x y) : ∀ᶠ i in U, r (x+y) i = r x i + r y i ∧ r (x*y) i = r x i * r y i := by
    have ha : quotient U (r (x+y)) = quotient U (r x + r y) := by rw [map_add, hr, hr, hr, map_add]
    have hb : quotient U (r (x*y)) = quotient U (r x * r y) := by rw [map_mul, hr, hr, hr, map_mul]
    exact ((quotient_eq _).mp ha).and ((quotient_eq _).mp hb)
  intro s
  have h : ∀ᶠ i in U, Matches e V W s (fun x => r x i) := by
    unfold Matches
    rw [eventually_all_finset]
    exact fun x _ => (hc x).and ((hv x).and ((eventually_all_finset _).mpr fun y _ => hm x y))
  obtain ⟨i, hi⟩ := h.exists
  exact ⟨_, hi⟩

end CatLib.Frobenius.ValuedDescent
