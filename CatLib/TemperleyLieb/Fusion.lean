/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, TemperleyLieb/Fusion, Lemmas/TemperleyLieb/JonesWenzlObject.
-/
module

public import CatLib.CategoryTheory.Monoidal.KaroubiLinear
public import CatLib.TemperleyLieb.JonesWenzl
public import CatLib.TemperleyLieb.Negligible
public import CatLib.TemperleyLieb.TensorIdeal
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension

@[expose] public section

/-
The semisimple quotient of the idempotent completion of the Temperley–Lieb category: the
Karoubi envelope divided by the negligible morphisms, its objects given by the Jones–Wenzl
idempotents, and the tensor product of objects.
-/

namespace CatLib.TemperleyLieb

open CategoryTheory

universe u

variable (k : Type u) [CommRing k] (δ : k)

/-- The relation on the morphisms of the idempotent completion (Karoubi envelope) of the
Temperley–Lieb category by which the negligible morphisms are divided out: two morphisms `f`, `g`
with the same source and target are related when the traces of `f` and of `g` composed with
`h` agree for every morphism `h` back, that is, when the difference of their underlying
morphisms of the Temperley–Lieb category is negligible. The quotient category
`CategoryTheory.Quotient (karoubiNegligibleRel k δ)` is the idempotent completion divided by
its negligible morphisms.

See more: sawin-roots-of-unity p.25
Convention: Sawin's relation is for tilting modules with the quantum trace; here it is on the idempotent completion of the Temperley–Lieb category with the Markov trace, and equal traces of `f` and `g` against every `h` are written as: the difference of the underlying Temperley–Lieb morphisms is negligible. -/
def karoubiNegligibleRel : HomRel (Idempotents.Karoubi (TLCat k δ)) :=
  fun _ _ f g => IsNegligible k δ (f.f - g.f)

instance karoubiNegligibleRel.congruence : Congruence (karoubiNegligibleRel k δ) where
  equivalence :=
    { refl := fun f => by
        unfold karoubiNegligibleRel
        rw [sub_self]
        exact isNegligible_zero
      symm := fun {f g} h => by
        unfold karoubiNegligibleRel at h ⊢
        rw [← neg_sub]
        exact h.neg
      trans := fun {f g h} h₁ h₂ => by
        unfold karoubiNegligibleRel at h₁ h₂ ⊢
        rw [← sub_add_sub_cancel f.f g.f h.f]
        exact h₁.add h₂ }
  comp_left := by
    intro _ _ _ f g g' h
    have h' : IsNegligible k δ (g.f - g'.f) := h
    show IsNegligible k δ (f.f ≫ g.f - f.f ≫ g'.f)
    rw [← Preadditive.comp_sub]
    exact h'.comp_left f.f
  comp_right := by
    intro _ _ _ f f' g h
    have h' : IsNegligible k δ (f.f - f'.f) := h
    show IsNegligible k δ (f.f ≫ g.f - f'.f ≫ g.f)
    rw [← Preadditive.sub_comp]
    exact h'.comp_right g.f

/-- The relation `karoubiNegligibleRel` is compatible with sums. -/
theorem karoubiNegligibleRel.add ⦃P Q : Idempotents.Karoubi (TLCat k δ)⦄ (f₁ f₂ g₁ g₂ : P ⟶ Q)
    (h : karoubiNegligibleRel k δ f₁ f₂) (h' : karoubiNegligibleRel k δ g₁ g₂) :
    karoubiNegligibleRel k δ (f₁ + g₁) (f₂ + g₂) := by
  have h₁ : IsNegligible k δ (f₁.f - f₂.f) := h
  have h₂ : IsNegligible k δ (g₁.f - g₂.f) := h'
  show IsNegligible k δ (f₁.f + g₁.f - (f₂.f + g₂.f))
  rw [add_sub_add_comm]
  exact h₁.add h₂

/-- The relation `karoubiNegligibleRel` is compatible with scalar multiples. -/
theorem karoubiNegligibleRel.smul (r : k) ⦃P Q : Idempotents.Karoubi (TLCat k δ)⦄
    (f₁ f₂ : P ⟶ Q) (h : karoubiNegligibleRel k δ f₁ f₂) :
    karoubiNegligibleRel k δ (r • f₁) (r • f₂) := by
  have h₁ : IsNegligible k δ (f₁.f - f₂.f) := h
  show IsNegligible k δ (r • f₁.f - r • f₂.f)
  rw [← smul_sub]
  exact h₁.smul r

noncomputable instance karoubiNegligibleRel.preadditive :
    Preadditive (Quotient (karoubiNegligibleRel k δ)) :=
  Quotient.preadditive _ (karoubiNegligibleRel.add k δ)

instance karoubiNegligibleRel.functor_additive :
    (Quotient.functor (karoubiNegligibleRel k δ)).Additive :=
  Quotient.functor_additive _ _

noncomputable instance karoubiNegligibleRel.linear :
    Linear k (Quotient (karoubiNegligibleRel k δ)) :=
  Quotient.linear k _ (karoubiNegligibleRel.smul k δ)

open Classical in
/-- The object `(a, f_a)` of the idempotent completion of the Temperley–Lieb category: the object
`a` together with the Jones–Wenzl idempotent `f_a` on `a` strands, the only element that
satisfies `IsJonesWenzlIdempotent` when one does.

See more: Etingof, Nikshych, Ostrik (2005), On fusion categories, Section 2, Examples, item 3
Convention: when no element of the Temperley–Lieb algebra on `a` strands is a Jones–Wenzl idempotent, as on two strands at loop value `0`, the object is `a` with its identity; the idempotent exists for all `a ≤ k + 1` at loop value `2 cos (π / (k + 2))`. -/
noncomputable def jwKaroubi (a : ℕ) : Idempotents.Karoubi (TLCat k δ) :=
  if h : ∃ f : TL k δ a, IsJonesWenzlIdempotent f then
    { X := TLCat.obj k δ a
      p := h.choose.asHom
      idem := congrArg End.asHom h.choose_spec.1 }
  else
    { X := TLCat.obj k δ a
      p := 𝟙 _
      idem := Category.comp_id _ }

variable {k δ} in
/-- The tensor product of two objects of the idempotent completion of the Temperley–Lieb
category: `(n, e) ⊗ (n', e') = (n + n', e ⊗ e')`, where `e ⊗ e'` is the juxtaposition of the
two idempotents.

See more: standard textbooks -/
noncomputable abbrev karoubiTensor (P Q : Idempotents.Karoubi (TLCat k δ)) :
    Idempotents.Karoubi (TLCat k δ) :=
  CatLib.KaroubiTensor.product P Q

end CatLib.TemperleyLieb

/-!
# The objects of the Jones–Wenzl idempotent

The idempotent of `jwKaroubi` is independent of the witness that was chosen: it comes from every
Jones–Wenzl idempotent there is, and from the element of Wenzl's recursion when the denominators
of that recursion are invertible. So does its image in the Karoubi envelope of the quotient by
the negligible morphisms.
-/

namespace CatLib.TemperleyLieb

open CategoryTheory

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- When the Temperley–Lieb algebra on `a` strands has a Jones–Wenzl idempotent `f`, the object
`jwKaroubi k δ a` is the object `a` with `f`, whichever witness of existence was chosen. -/
theorem jwKaroubi_of_isJonesWenzlIdempotent {a : ℕ} {f : TL k δ a}
    (hf : IsJonesWenzlIdempotent f) :
    jwKaroubi k δ a = ⟨TLCat.obj k δ a, f.asHom, congrArg End.asHom hf.1⟩ := by
  have hex : ∃ g : TL k δ a, IsJonesWenzlIdempotent g := ⟨f, hf⟩
  have huniq : hex.choose = f :=
    ((isInternalClasp_iff_isJonesWenzlIdempotent _).2 hf).eq
      ((isInternalClasp_iff_isJonesWenzlIdempotent _).2 hex.choose_spec)
  have key : ∀ (x : TL k δ a) (hx : x * x = x), x = f →
      (⟨TLCat.obj k δ a, x.asHom, congrArg End.asHom hx⟩ : Idempotents.Karoubi (TLCat k δ)) =
        ⟨TLCat.obj k δ a, f.asHom, congrArg End.asHom hf.1⟩ := by
    rintro x hx rfl
    rfl
  exact (dite_eq_left hex).trans (key _ hex.choose_spec.1 huniq)

/-- When the Chebyshev values `Δ 0, …, Δ (a - 1)` are units, the object `jwKaroubi k δ a` is
the object `a` with the element of Wenzl's recursion. -/
theorem jwKaroubi_of_isUnit {a : ℕ}
    (hΔ : ∀ j : ℕ, j < a → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    jwKaroubi k δ a = ⟨TLCat.obj k δ a, (jonesWenzl k δ a).asHom, congrArg End.asHom (jonesWenzl_mul_self hΔ)⟩ :=
  jwKaroubi_of_isJonesWenzlIdempotent (isJonesWenzlIdempotent_jonesWenzl hΔ)

/-- When the Chebyshev values `Δ 0, …, Δ (j - 1)` are units, the functor that the quotient by
the negligible morphisms induces between the Karoubi envelopes sends `jwKaroubi k δ j` to the
object `j` of the quotient with the class of the element of Wenzl's recursion. -/
theorem functorExtension₂_obj_jwKaroubi_of_isUnit {j : ℕ}
    (hΔ : ∀ l : ℕ, l < j → IsUnit ((Polynomial.Chebyshev.S k l).eval δ)) :
    ((Idempotents.functorExtension₂ _ _).obj (Quotient.functor (negligibleRel k δ))).obj
        (jwKaroubi k δ j) =
      ⟨⟨TLCat.obj k δ j⟩, (Quotient.functor (negligibleRel k δ)).map
        (jonesWenzl k δ j).asHom,
        (Functor.map_comp _ _ _).symm.trans
          (congrArg (fun e : TLCat.obj k δ j ⟶ TLCat.obj k δ j =>
            (Quotient.functor (negligibleRel k δ)).map e) (congrArg End.asHom (jonesWenzl_mul_self hΔ)))⟩ := by
  rw [jwKaroubi_of_isUnit hΔ]
  rfl

end CatLib.TemperleyLieb
