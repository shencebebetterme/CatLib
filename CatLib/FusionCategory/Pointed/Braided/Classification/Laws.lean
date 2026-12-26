/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleGroup.Laws
public import CatLib.Models.GradedVec.Scalar.PointedSystem
public import CatLib.TensorCategory.BraidedEquivalence

@[expose] public section
open CatLib
/-! # Pointed braided fusion categories are skeletal models -/

universe w v u u₁

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology PointedCenter

namespace CatLib.TensorCategory

namespace VecG

variable {k : Type u₁} [Field k] {G : Type w} [CommGroup G] {ω : associatorCocycles G kˣ}

/-- If the exchange multiplied by `c` is a braiding of `Vec_G^ω`, then `(ω, c)` is an abelian
3-cocycle. -/
theorem laws_of_braiding [B : BraidedCategory (VecG k ω)] (c : G → G → kˣ)
    (hB : ∀ X Y : VecG k ω, β_ X Y = braidingIso c X Y) : AbelianThreeCocycle.Laws ω.1 c := by
  refine ⟨ω.2, fun a b d => Units.ext ?_, fun a b d => Units.ext ?_⟩
  · have h := BraidedCategory.hexagon_forward (single k ω a) (single k ω b) (single k ω d)
    simp only [hB] at h
    rw [braidingIso_hom c _ (_ ⊗ _), braidingIso_hom c (single k ω a) (single k ω b),
      braidingIso_hom c (single k ω a) (single k ω d), associator_hom_eq, associator_hom_eq,
      associator_hom_eq, mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono,
      mono_comp_mono, mono_comp_mono] at h
    have h₁ := congrArg (fun f => mat f ((PUnit.unit, PUnit.unit), PUnit.unit)
      (PUnit.unit, PUnit.unit, PUnit.unit)) h
    simp only [mat_mono_apply] at h₁
    change (ω.1 a b d : k) * ((c a (b * d) : k) * (ω.1 b d a : k)) =
      (c a b : k) * ((ω.1 b a d : k) * (c a d : k)) at h₁
    simp only [Units.val_mul]
    linear_combination h₁
  · have h := BraidedCategory.hexagon_reverse (single k ω a) (single k ω b) (single k ω d)
    simp only [hB] at h
    rw [braidingIso_hom c (_ ⊗ _), braidingIso_hom c (single k ω b) (single k ω d),
      braidingIso_hom c (single k ω a) (single k ω d), associator_inv_eq, associator_inv_eq,
      associator_inv_eq, mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono,
      mono_comp_mono, mono_comp_mono] at h
    have h₁ := congrArg (fun f => mat f (PUnit.unit, PUnit.unit, PUnit.unit)
      ((PUnit.unit, PUnit.unit), PUnit.unit)) h
    simp only [mat_mono_apply] at h₁
    change (((ω.1 a b d)⁻¹ : kˣ) : k) * ((c (a * b) d : k) * (((ω.1 d a b)⁻¹ : kˣ) : k)) =
      (c b d : k) * ((((ω.1 a d b)⁻¹ : kˣ) : k) * (c a d : k)) at h₁
    simp only [Units.val_mul]
    linear_combination h₁

/-- A linear monoidal equivalence out of `Vec_G^ω` that carries the exchange multiplied by the
scalars of an abelian 3-cocycle over `ω` to the braiding is a braided equivalence. -/
theorem exists_isBraidedEquivalence_of_cocycle_eq {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] {x : G → C}
    (ζ : AbelianThreeCocycle.cocycles G kˣ) (hω : AbelianThreeCocycle.associator ζ = ω)
    (F : VecG k ω ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k] [F.IsEquivalence]
    (hF : ∀ X Y : VecG k ω, Functor.LaxMonoidal.μ F X Y ≫
        F.map (braidingIso ζ.1.2 X Y).hom =
      (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X)
    (hx : ∀ g, Nonempty (F.obj (single k ω g) ≅ x g)) :
    ∃ (F' : VecG k (AbelianThreeCocycle.associator ζ) ⥤ C) (_ : F'.Braided),
      IsBraidedEquivalence k F' ∧ ∀ g, Nonempty (F'.obj (single k _ g) ≅ x g) := by
  subst hω
  let hB : F.Braided := { braided := hF }
  exact ⟨F, hB, ⟨IsFaithfulExactLinear.of_isEquivalence F, inferInstance⟩, hx⟩

end VecG

namespace IsGroupOfSimples

variable {k : Type u₁} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion k C] {G : Type w} [CommGroup G]
  {x : G → C}

/-- A pointed braided fusion category over an algebraically closed field with group of simple
objects `G` is the image of a skeletal model by a braided equivalence taking `δ_g` to `x g`. -/
theorem exists_isBraidedEquivalence_vecG (hx : IsGroupOfSimples x) :
    ∃ (ζ : AbelianThreeCocycle.cocycles G kˣ) (F : VecG k (AbelianThreeCocycle.associator ζ) ⥤ C)
      (_ : F.Braided), IsBraidedEquivalence k F ∧
        ∀ g, Nonempty (F.obj (VecG.single k _ g) ≅ x g) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  have := AdmitsLocallyFinite.hasKernels k C
  let P : GroupFamily k C G :=
    { obj := x
      mulIso := fun a b => (hx.tensor_iso a b).some
      unitIso := (hx.unit_iso hx.simple_unit).some.symm
      exists_smul := fun g f => by
        have := hx.simple g
        obtain ⟨a, ha⟩ := exists_smul_id_eq (AdmitsLocallyFinite.bijective_algebraMap_end k (x g)) f
        exact ⟨a, ha.symm⟩
      id_ne_zero := fun g => haveI := hx.simple g; id_nonzero (x g) }
  -- the braiding scalars
  have hc : ∀ a b, ∃ r : kˣ, (β_ (P.obj a) (P.obj b)).hom ≫ (P.mulIso b a).hom =
      (r : k) • ((P.mulIso a b).hom ≫ P.eqHom (a * b) (b * a)) := fun a b => by
    obtain ⟨r, hr⟩ := P.exists_units_smul_iso (P.eqIso (_root_.mul_comm a b))
      ((P.mulIso a b).symm ≪≫ β_ (P.obj a) (P.obj b) ≪≫ P.mulIso b a)
    refine ⟨r, ?_⟩
    have h := congrArg (fun f => (P.mulIso a b).hom ≫ f) hr
    simpa [P.eqIso_hom] using h
  choose c hc using hc
  have hcomp : ∀ X Y : VecG k P.cocycle, Functor.LaxMonoidal.μ P.vecFunctor X Y ≫
      P.vecFunctor.map (VecG.braidingIso c X Y).hom =
      (β_ (P.vecFunctor.obj X) (P.vecFunctor.obj Y)).hom ≫
        Functor.LaxMonoidal.μ P.vecFunctor Y X :=
    fun X Y => P.tensorator_comp_matHom_braiding c hc X.deg Y.deg
  -- the hexagon axioms of `C` make `(ω, c)` an abelian cocycle
  have hζ : AbelianThreeCocycle.Laws P.cocycle.1 c := by
    let B : BraidedCategory (VecG k P.cocycle) :=
      BraidedCategory.ofFaithful P.vecFunctor (VecG.braidingIso c) hcomp
    exact VecG.laws_of_braiding c fun _ _ => rfl
  have hzero : ∀ a b : G, a ≠ b → ∀ f : P.obj a ⟶ P.obj b, f = 0 := by
    intro a b hab f
    by_contra hf
    have : Simple (P.obj a) := hx.simple a
    have : Simple (P.obj b) := hx.simple b
    have : IsIso f := isIso_of_hom_simple hf
    exact hab (hx.eq_of_iso (asIso f))
  have hsum : ∀ Y : C, ∃ (n : ℕ) (a : Fin n → G), Nonempty (P.sumObj a ≅ Y) := by
    intro Y
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := CatLib.HasSimpleBiproducts.decompose Y
    choose a ha using fun j => hx.exists_iso (S j) (hS j)
    exact ⟨n, a, ⟨biproduct.mapIso (fun j => (ha j).some.symm) ≪≫
      (biproduct.uniqueUpToIso S hb).symm ≪≫ i.symm⟩⟩
  have := P.vecFunctor_isEquivalence hzero hsum
  let ζ : AbelianThreeCocycle.cocycles G kˣ := ⟨(P.cocycle.1, c), hζ⟩
  exact ⟨ζ, VecG.exists_isBraidedEquivalence_of_cocycle_eq (ω := P.cocycle) ζ rfl P.vecFunctor hcomp
    fun g => ⟨biproductUniqueIso fun _ : PUnit => x g⟩⟩

end IsGroupOfSimples

end CatLib.TensorCategory
