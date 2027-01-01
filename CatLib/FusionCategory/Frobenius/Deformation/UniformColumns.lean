/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:03:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.RationalResidues

/-! # Counting columns of sums with coefficients in a finite field
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {V I X Y Z : Type} {m : V → ℕ} {U : V → Prop}

/-- The image of a family at any one degree has uniformly bounded size. -/
def ColumnBound (m : V → ℕ) (U : V → Prop) (f : V → X) : Prop :=
  UniformValues fun n => {x | ∃ v, U v ∧ m v = n ∧ f v = x}

theorem ColumnBound.combine {f : V → X} {g : V → Y} {h : V → Z}
    (a : ColumnBound m U f) (b : ColumnBound m U g)
    (F : ℕ → X → Y → Z) (eq : ∀ v, U v → h v = F (m v) (f v) (g v)) :
    ColumnBound m U h := by
  obtain ⟨c,t⟩ := a
  obtain ⟨d,u⟩ := b
  refine ⟨c*d,fun n => ?_⟩
  obtain ⟨S,r,i⟩ := t n
  obtain ⟨T,s,j⟩ := u n
  refine ⟨(S ×ˢ T).image (fun p => F n p.1 p.2),Finset.card_image_le.trans ?_,?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul r s
  rintro _ ⟨v,p,e,rfl⟩
  subst n
  exact Finset.mem_image.mpr ⟨(f v,g v),Finset.mem_product.mpr
    ⟨i ⟨v,p,rfl,rfl⟩,j ⟨v,p,rfl,rfl⟩⟩,(eq v p).symm⟩

theorem ColumnBound.reflect {P : ℕ → Set Z} {f : V → X} (a : ColumnBound m U f)
    (F : ℕ → Z → X) (inj : ∀ n, Injective (F n))
    (e : ∀ n, ∀ z ∈ P n, ∃ v, U v ∧ m v = n ∧ f v = F n z) :
    UniformValues P := by
  obtain ⟨b,w⟩ := a
  refine ⟨b,fun n => ?_⟩
  obtain ⟨S,r,h⟩ := w n
  refine ⟨S.preimage (F n) (inj n).injOn,le_trans ?_ r,?_⟩
  · exact Finset.card_le_card_of_injOn (F n) (fun _ a => Finset.mem_preimage.mp a) (inj n).injOn
  exact fun z hz => Finset.mem_preimage.mpr (h (e n z hz))

variable {R : Type} [Field R] [Fintype R]

/-- There are at most `q ^ b` sums of a list of at most `b` vectors,
even when repetitions and arbitrary coefficients are allowed. -/
theorem span_count (S : Finset (I → R)) :
    ∃ T : Finset (I → R), T.card ≤ Fintype.card R ^ S.card ∧
      (Submodule.span R (S : Set (I → R)) : Set (I → R)) ⊆ T := by
  let Φ (a : S → R) := ∑ i : S, a i • i.val
  refine ⟨Finset.univ.image Φ,Finset.card_image_le.trans ?_,?_⟩
  · simp
  intro x h
  obtain ⟨a,t⟩ := (Submodule.mem_span_range_iff_exists_fun
    (R := R) (v := (Subtype.val : S → (I → R))) (x := x)).mp (by simpa using h)
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,t⟩

theorem ColumnBound.of_span {f : V → I → R} {b : ℕ}
    (h : ∀ n, ∃ S : Finset (I → R), S.card ≤ b ∧
      ∀ v, U v → m v = n → f v ∈ Submodule.span R (S : Set (I → R))) :
    ColumnBound m U f := by
  refine ⟨Fintype.card R ^ b,fun n => ?_⟩
  obtain ⟨S,l,w⟩ := h n
  obtain ⟨T,a,j⟩ := span_count S
  refine ⟨T,a.trans (Nat.pow_le_pow_right Fintype.card_pos l),?_⟩
  rintro _ ⟨v,p,e,rfl⟩
  exact j (w v p e)

end CatLib.Frobenius.Deformation
