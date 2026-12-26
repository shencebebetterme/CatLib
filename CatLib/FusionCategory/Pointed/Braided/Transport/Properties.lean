/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.PointedBraided.Transport.
-/
module
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.Functor.Equivalence.Properties
public import CatLib.FusionCategory.Pointed.Braided.Transport
public import CatLib.TensorCategory.SimpleGroup.Properties

@[expose] public section
open CatLib
/-! # Self-braiding scalars of pointed braided categories and their transport -/

universe w w' w'' v v₁ v₂ u u₁ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- In an algebraically closed field every unit has an `n`-th root among the units, `n ≠ 0`. -/
theorem Units.exists_pow_eq_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k] (x : kˣ) (n : ℕ)
    (hn : n ≠ 0) : ∃ y : kˣ, y ^ n = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) (Nat.pos_of_ne_zero hn)
  have hz0 : z ≠ 0 := fun h => x.ne_zero (by rw [← hz, h, zero_pow hn])
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

namespace CatLib.TensorCategory

section Fusion

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion k C] {G : Type w'} [Group G]
  {x : G → C}

/-- In a pointed braided fusion category over an algebraically closed field the braiding of
`x g` with itself, and with it that of every object isomorphic to `x g`, is a unit scalar. -/
theorem IsGroupOfSimples.exists_units_braiding_self (hx : IsGroupOfSimples x) :
    ∃ q : G → kˣ, ∀ (g : G) (X : C), Nonempty (X ≅ x g) →
      (β_ X X).hom = (q g : k) • 𝟙 (X ⊗ X) := by
  have hs : ∀ g, ∃ a : kˣ, (β_ (x g) (x g)).hom = (a : k) • 𝟙 (x g ⊗ x g) := by
    intro g
    have : Simple (x g ⊗ x g) := hx.simple_tensor (hx.simple g) (hx.simple g)
    obtain ⟨a, ha⟩ := (AdmitsLocallyFinite.bijective_algebraMap_end k (x g ⊗ x g)).2
      (End.of (β_ (x g) (x g)).hom)
    have ha' : (β_ (x g) (x g)).hom = a • 𝟙 (x g ⊗ x g) := by
      exact (congrArg End.asHom ha).symm

    have ha0 : a ≠ 0 := fun h0 => by
      have h1 := (β_ (x g) (x g)).hom_inv_id
      rw [ha', h0, zero_smul, zero_comp] at h1
      exact id_nonzero _ h1.symm
    exact ⟨Units.mk0 a ha0, ha'⟩
  choose q hq using hs
  exact ⟨q, fun g X ⟨e⟩ => braiding_self_eq_smul_of_iso e.symm (hq g)⟩

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [AdmitsFusion k D] {H : Type w''} [Group H] {y : H → D}

omit [IsAlgClosed k] [AdmitsFusion k C] [AdmitsFusion k D] in
/-- A braided equivalence induces an isomorphism of groups of simple objects under which the
self-braiding scalars correspond. -/
theorem IsBraidedEquivalence.exists_mulEquiv_braiding_self {F : C ⥤ D} [F.Braided]
    (hF : IsBraidedEquivalence k F) (hx : IsGroupOfSimples x) (hy : IsGroupOfSimples y)
    {q : G → kˣ} {r : H → kˣ}
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : k) • 𝟙 (x g ⊗ x g))
    (hr : ∀ h, (β_ (y h) (y h)).hom = (r h : k) • 𝟙 (y h ⊗ y h)) :
    ∃ e : G ≃* H, (∀ g, Nonempty (F.obj (x g) ≅ y (e g))) ∧ ∀ g, r (e g) = q g := by
  have := hF.2
  have := hF.1.additive
  have := hF.1.linear
  obtain ⟨e, he⟩ := (hx.map_of_isEquivalence F).exists_mulEquiv hy
  refine ⟨e, he, fun g => Units.ext ?_⟩
  have := hy.simple_tensor (hy.simple (e g)) (hy.simple (e g))
  exact smul_left_injective k (id_nonzero _) ((hr (e g)).symm.trans
    (braiding_self_eq_smul_of_iso (he g).some (map_braiding_self_eq_smul F (hq g))))

end Fusion

end CatLib.TensorCategory
