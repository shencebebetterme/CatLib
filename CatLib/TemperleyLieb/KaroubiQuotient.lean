/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TemperleyLieb/NegligibleGenerated.
-/
module

public import CatLib.TemperleyLieb.Semisimplification

@[expose] public section

namespace CatLib.TemperleyLieb

open CategoryTheory Polynomial

universe u

section Fusion

open CategoryTheory.Semisimple

variable (K : Type u) [Field K] (δ : K)

/-- A morphism of the Temperley–Lieb category is sent to zero in the quotient of the idempotent
completion by the negligible morphisms exactly when it is negligible. -/
theorem toKaroubi_comp_functor_map_eq_zero_iff {a b : TLCat K δ} (x : a ⟶ b) :
    (Idempotents.toKaroubi (TLCat K δ) ⋙ Quotient.functor (karoubiNegligibleRel K δ)).map x = 0 ↔
      IsNegligible K δ x := by
  constructor
  · intro h
    have h1 : (Quotient.functor (karoubiNegligibleRel K δ)).map
        ((Idempotents.toKaroubi (TLCat K δ)).map x) =
        (Quotient.functor (karoubiNegligibleRel K δ)).map 0 := by
      rw [Functor.map_zero]
      exact h
    have h2 : IsNegligible K δ (x - 0) := (Quotient.functor_map_eq_iff _ _ _).mp h1
    rwa [sub_zero] at h2
  · intro h
    have h3 : IsNegligible K δ (x - 0) := by rwa [sub_zero]
    have h2 : karoubiNegligibleRel K δ ((Idempotents.toKaroubi (TLCat K δ)).map x) 0 := h3
    have h1 : (Quotient.functor (karoubiNegligibleRel K δ)).map
        ((Idempotents.toKaroubi (TLCat K δ)).map x) =
        (Quotient.functor (karoubiNegligibleRel K δ)).map 0 :=
      CategoryTheory.Quotient.sound _ h2
    rw [Functor.comp_map, h1, Functor.map_zero]

/-- **The Schur family of the quotient of the idempotent completion.** If the Chebyshev values
`Δ 0, …, Δ (s - 1)` at the loop value are not zero and `Δ s` vanishes, then in the quotient of
the idempotent completion of the Temperley–Lieb category by the negligible morphisms the objects
given by the Jones–Wenzl idempotents on fewer than `s` strands form a Hom-orthogonal family of
nonzero objects with scalar endomorphisms, and every object is a finite direct sum of members
of the family. -/
theorem karoubiQuotient_schur (s : ℕ) (hΔ : ∀ l : ℕ, l < s → (Chebyshev.S K l).eval δ ≠ 0)
    (hs : (Chebyshev.S K s).eval δ = 0) :
    HomOrthogonal (fun i : Fin s =>
        (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ i)) ∧
      (∀ (i : Fin s) (g : (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ i) ⟶
          (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ i)),
        ∃ a : K, g = a • 𝟙 _) ∧
      (∀ i : Fin s, 𝟙 ((Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ i)) ≠ 0) ∧
      ∀ Y : Quotient (karoubiNegligibleRel K δ), Nonempty (Decomposition (fun i : Fin s =>
        (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ i)) Y) := by
  have hidem : ∀ i : Fin s, jonesWenzl K δ i * jonesWenzl K δ i = jonesWenzl K δ i :=
    fun i => jonesWenzl_mul_self fun l hl => (hΔ l (hl.trans i.2)).isUnit
  let P : Fin s → Idempotents.Karoubi (TLCat K δ) := fun i =>
    ⟨TLCat.obj K δ i, (jonesWenzl K δ i).asHom, congrArg End.asHom (hidem i)⟩
  have hS : (fun i : Fin s => jwKaroubi K δ i) = P :=
    funext fun i => jwKaroubi_of_isUnit fun l hl => (hΔ l (hl.trans i.2)).isUnit
  suffices key : ∀ S : Fin s → Idempotents.Karoubi (TLCat K δ), S = P →
      HomOrthogonal (fun i : Fin s => (Quotient.functor (karoubiNegligibleRel K δ)).obj (S i)) ∧
      (∀ (i : Fin s) (g : (Quotient.functor (karoubiNegligibleRel K δ)).obj (S i) ⟶
          (Quotient.functor (karoubiNegligibleRel K δ)).obj (S i)), ∃ a : K, g = a • 𝟙 _) ∧
      (∀ i : Fin s, 𝟙 ((Quotient.functor (karoubiNegligibleRel K δ)).obj (S i)) ≠ 0) ∧
      ∀ Y : Quotient (karoubiNegligibleRel K δ), Nonempty (Decomposition (fun i : Fin s =>
        (Quotient.functor (karoubiNegligibleRel K δ)).obj (S i)) Y) from
    key (fun i => jwKaroubi K δ i) hS
  rintro S rfl
  obtain ⟨o, hsc, hne, -, hdec⟩ := schur_of_negligible_kernel
    (Idempotents.toKaroubi (TLCat K δ) ⋙ Quotient.functor (karoubiNegligibleRel K δ))
    (fun c x => rfl) (toKaroubi_comp_functor_map_eq_zero_iff K δ)
    (fun Y => ⟨Y.as.X, (Quotient.functor (karoubiNegligibleRel K δ)).map
        (Idempotents.Karoubi.decompId_i Y.as),
      (Quotient.functor (karoubiNegligibleRel K δ)).map (Idempotents.Karoubi.decompId_p Y.as),
      by
        rw [← Functor.map_comp, ← Idempotents.Karoubi.decompId, CategoryTheory.Functor.map_id]
        rfl⟩) s hΔ hs (fun j => (jonesWenzl K δ j).asHom) (fun _ => rfl)
    (fun i => (Quotient.functor (karoubiNegligibleRel K δ)).obj (P i))
    (fun i => (Quotient.functor (karoubiNegligibleRel K δ)).map
      (Idempotents.Karoubi.decompId_i (P i)))
    (fun i => (Quotient.functor (karoubiNegligibleRel K δ)).map
      (Idempotents.Karoubi.decompId_p (P i)))
    (fun i => by
      rw [← Functor.map_comp, ← Idempotents.Karoubi.decompId, CategoryTheory.Functor.map_id])
    (fun i => by
      rw [← Functor.map_comp, ← Idempotents.Karoubi.decomp_p]
      rfl)
  exact ⟨o, hsc, hne, hdec⟩

/-- If the Chebyshev values `Δ 0, …, Δ (s - 1)` at the loop value are not zero and `Δ s`
vanishes, then the object given by the Jones–Wenzl idempotent on `s` strands is a zero object of
the quotient of the idempotent completion by the negligible morphisms. -/
theorem isZero_functor_obj_jwKaroubi (s : ℕ)
    (hΔ : ∀ l : ℕ, l < s → (Chebyshev.S K l).eval δ ≠ 0) (hs : (Chebyshev.S K s).eval δ = 0) :
    Limits.IsZero ((Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ s)) := by
  have hidem : jonesWenzl K δ s * jonesWenzl K δ s = jonesWenzl K δ s :=
    jonesWenzl_mul_self fun l hl => (hΔ l hl).isUnit
  have hS : jwKaroubi K δ s = ⟨TLCat.obj K δ s, (jonesWenzl K δ s).asHom, congrArg End.asHom hidem⟩ :=
    jwKaroubi_of_isUnit fun l hl => (hΔ l hl).isUnit
  rw [hS, Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
    ← (Quotient.functor (karoubiNegligibleRel K δ)).map_zero]
  refine CategoryTheory.Quotient.sound _ ?_
  have key : ∀ x : TLCat.obj K δ s ⟶ TLCat.obj K δ s, IsNegligible K δ x →
      IsNegligible K δ (x - 0) := fun x hx => by rwa [sub_zero]
  exact key _ (isNegligible_jonesWenzl s hΔ hs _ rfl)

/-- **Semisimplicity of the quotient of the idempotent completion.** If the Chebyshev values
`Δ 0, …, Δ (s - 1)` at the loop value are not zero and `Δ s` vanishes, then the quotient of the
idempotent completion of the Temperley–Lieb category by the negligible morphisms is a semisimple
category, and its simple objects are, up to isomorphism and without repetition, the objects given
by the Jones–Wenzl idempotents on fewer than `s` strands. -/
theorem semisimple_karoubiQuotient (s : ℕ)
    (hΔ : ∀ l : ℕ, l < s → (Chebyshev.S K l).eval δ ≠ 0) (hs : (Chebyshev.S K s).eval δ = 0) :
    CatLib.HasSimpleBiproducts (Quotient (karoubiNegligibleRel K δ)) ∧
      (∀ i : Fin s, Simple ((Quotient.functor (karoubiNegligibleRel K δ)).obj
        (jwKaroubi K δ i))) ∧
      (∀ i j : Fin s, Nonempty ((Quotient.functor (karoubiNegligibleRel K δ)).obj
        (jwKaroubi K δ i) ≅ (Quotient.functor (karoubiNegligibleRel K δ)).obj
          (jwKaroubi K δ j)) → i = j) ∧
      ∀ Y : Quotient (karoubiNegligibleRel K δ), Simple Y → ∃ i : Fin s,
        Nonempty (Y ≅ (Quotient.functor (karoubiNegligibleRel K δ)).obj (jwKaroubi K δ i)) := by
  obtain ⟨o, hsc, hne, hdec⟩ := karoubiQuotient_schur K δ s hΔ hs
  exact isSemisimple_of_forall_decomposition o hsc hne hdec

end Fusion

end CatLib.TemperleyLieb
