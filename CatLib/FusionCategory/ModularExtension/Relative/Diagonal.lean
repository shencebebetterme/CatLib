/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.FusionCategory.ModularExtension.Relative.CanonicalAlgebra
public import CatLib.FusionCategory.TwoSummandAlgebra.Involution
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Solvable.Fusion
public import CatLib.CategoryTheory.Monoidal.InversePairing

@[expose] public section

open CatLib CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v₁ v u₁ u₂ u₃ u₄

namespace CatLib.FusionCategory

open CatLib.TensorCategory CatLib.TensorCategory.CanonicalAlgebra

/-- Gluing is invariant under transport by an algebra isomorphism. -/
theorem IsGluingAlgebra.of_iso {E : Type*} [Category* E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [BraidedCategory E] {P : Type*} [Category* P] [Preadditive P]
    [Linear ℂ P] [MonoidalCategory P] {F : E × E ⥤ P} [F.Monoidal]
    {A B : P} [MonObj A] [MonObj B] (h : IsGluingAlgebra F A) (e : A ≅ B) [IsMonHom e.hom] :
    IsGluingAlgebra F B := by
  obtain ⟨hE, Q, _, _, _, _, D, _, t, _, u, R, _, adj, G, _, v, i, hD, ht, hu, ha, hg, hl, hv, hi⟩ := h
  exact ⟨hE, Q, ‹_›, ‹_›, ‹_›, ‹_›, D, ‹_›, t, ‹_›, u, R, ‹_›, adj, G, ‹_›, v, i ≪≫ e,
    hD, ht, hu, ha, hg, hl, hv, by dsimp; infer_instance⟩

namespace RelativeProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- A biproduct of two objects is their binary biproduct. -/
theorem exists_bicone_biproduct {C : Type u₁} [Category.{v₁} C] [Preadditive C] {J : Type u₂}
    [Finite J] {f : J → C} [HasBiproduct f] {a b : J} (hab : a ≠ b) (h : ∀ j, j = a ∨ j = b)
    {X Y : C} (i : f a ≅ X) (j : f b ≅ Y) :
    ∃ c : BinaryBicone X Y, Nonempty c.IsBilimit ∧ Nonempty (⨁ f ≅ c.pt) := by
  classical
  have := Fintype.ofFinite J
  let c : BinaryBicone X Y :=
    { pt := ⨁ f
      fst := biproduct.π f a ≫ i.hom
      snd := biproduct.π f b ≫ j.hom
      inl := i.inv ≫ biproduct.ι f a
      inr := j.inv ≫ biproduct.ι f b
      inl_fst := by simp
      inl_snd := by simp [biproduct.ι_π_ne_assoc f hab]
      inr_fst := by simp [biproduct.ι_π_ne_assoc f hab.symm]
      inr_snd := by simp }
  refine ⟨c, ⟨isBinaryBilimitOfTotal c ?_⟩, ⟨Iso.refl _⟩⟩
  have h1 : (Finset.univ : Finset J) = {a, b} := by
    ext k
    simpa using h k
  have h2 : ∑ k, biproduct.π f k ≫ biproduct.ι f k = 𝟙 (⨁ f) :=
    IsBilimit.total (biproduct.isBilimit f)
  rw [h1, Finset.sum_pair hab] at h2
  simpa [c] using h2

variable {E : Type u₁} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
  [AdmitsFusion ℂ E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [HasFiniteBiproducts P]
  (ι : E ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ]
  (κ : E ⥤ N) [κ.Braided] [κ.Additive] [κ.Linear ℂ]
  (T : M × N ⥤ P) [T.Monoidal]

variable {s : E} [Simple s] (hs : ¬Nonempty (s ≅ 𝟙_ E))
  (hE : ∀ X : E, Simple X → Nonempty (X ≅ 𝟙_ E) ∨ Nonempty (X ≅ s))
  (ε : s ⊗ s ≅ 𝟙_ E)

include hs hE ε

omit [MonoidalPreadditive E] [MonoidalLinear ℂ E] [Preadditive M] [Linear ℂ M] [Preadditive N]
  [Linear ℂ N] [Linear ℂ P] [MonoidalPreadditive P] [ι.Additive] [ι.Linear ℂ] [κ.Additive]
  [κ.Linear ℂ] in
/-- The two simple classes give the unit and the diagonal object in the gluing algebra. -/
theorem exists_bicone_glue :
    ∃ b : BinaryBicone (𝟙_ P) (T.obj (ι.obj s, κ.obj s)),
      Nonempty b.IsBilimit ∧ Nonempty (glue ι κ T ≅ b.pt) := by
  have : Simple (𝟙_ E) := by
    let _ := AdmitsMultitensor.rigidCategory ℂ E
    let _ := AdmitsFusion.withDuals ℂ E
    exact FusionCategory.simpleUnit ℂ
  have hne : SimpleClass.of (𝟙_ E) ≠ SimpleClass.of s :=
    fun h => hs (SimpleClass.of_eq_iff.mp h.symm)
  let e₀ := SimpleClass.repOfIso (𝟙_ E)
  let e₁ := SimpleClass.repOfIso s
  let d₀ : ((SimpleClass.of (𝟙_ E)).repᘁ : E) ≅ 𝟙_ E :=
    rightDualIso inferInstance (exactPairingCongrLeft e₀)
  let := (exactPairing_of_tensorIso ε.symm ε).choose
  let d₁ : ((SimpleClass.of s).repᘁ : E) ≅ s :=
    rightDualIso inferInstance (exactPairingCongrLeft e₁)
  let _ := CanonicalAlgebra.fintypeSimpleClass E
  exact exists_bicone_biproduct
    (f := summand (pairFunctor (RevBraided.toRev ι) κ (revRev T))
      (fun c : SimpleClass E => c.rep) (fun c => (c.rep)ᘁ))
    hne
    (fun c => by
      rw [← SimpleClass.of_rep c, SimpleClass.of_eq_iff, SimpleClass.of_eq_iff]
      exact hE _ inferInstance)
    (T.mapIso (Iso.prod (ι.mapIso d₀ ≪≫ (Functor.Monoidal.εIso ι).symm)
      (κ.mapIso e₀ ≪≫ (Functor.Monoidal.εIso κ).symm)) ≪≫ (Functor.Monoidal.εIso T).symm)
    (T.mapIso (Iso.prod (ι.mapIso d₁) (κ.mapIso e₁)))

variable [BraidedCategory P] [MonoidalLinear ℂ P] [AdmitsFusion ℂ M] [AdmitsFusion ℂ N]
  [ι.Full] [ι.Faithful] [κ.Full] [κ.Faithful]
  (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T)

include hT hb

omit [HasFiniteBiproducts P] [RightRigidCategory E] in
/-- Transport the canonical gluing algebra to any chosen direct sum. -/
theorem exists_isGluingAlgebra_of_involution
    {b : BinaryBicone (𝟙_ P) (T.obj (ι.obj s, κ.obj s))} (h : b.IsBilimit) :
    ∃ _ : MonObj b.pt, IsConnectedEtaleAlgebraObject ℂ b.pt ∧
      IsGluingAlgebra (ι.prod κ ⋙ T) b.pt := by
  let _ := AdmitsMultitensor.rigidCategory ℂ E
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have := hT.isFusion
  have := hT.hasFiniteBiproducts
  obtain ⟨c, ⟨hc⟩, ⟨i⟩⟩ := exists_bicone_glue ι κ T hs hE ε
  let e : glue ι κ T ≅ b.pt := i ≪≫ hc.isLimit.conePointUniqueUpToIso h.isLimit
  let _ := MonObj.ofIso e
  exact ⟨inferInstance, (isCondensable_glue ι κ T hb).of_iso e,
    (isGluingAlgebra_glue _ _ _).of_iso e⟩

omit [HasFiniteBiproducts P] [RightRigidCategory E] in
open MonObj in
/-- Recognition of the gluing algebra by its unit and multiplication on the diagonal object. -/
theorem isGluingAlgebra_iff_of_involution {A : P} [MonObj A]
    (hA : IsConnectedEtaleAlgebraObject ℂ A) :
    IsGluingAlgebra (ι.prod κ ⋙ T) A ↔
      ∃ (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj s, κ.obj s))) (e : A ≅ b.pt),
        Nonempty b.IsBilimit ∧ η[A] ≫ e.hom = b.inl ∧
        ∃ φ : T.obj (ι.obj s, κ.obj s) ⊗ T.obj (ι.obj s, κ.obj s) ≅ 𝟙_ P,
          ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A] := by
  let _ := AdmitsMultitensor.rigidCategory ℂ E
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have := hT.isFusion
  let _ := AdmitsMultitensor.rigidCategory ℂ P
  let _ := AdmitsFusion.withDuals ℂ P
  let _ := Abelian.hasFiniteBiproducts (C := P)
  obtain ⟨b, ⟨hb₁⟩, ⟨i⟩⟩ := exists_bicone_glue ι κ T hs hE ε
  let F := ι.prod κ ⋙ T
  let t : F.obj (s, s) ⊗ F.obj (s, s) ≅ 𝟙_ P :=
    Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (Iso.prod ε ε) ≪≫ (Functor.Monoidal.εIso F).symm
  let u := i ≪≫ hb₁.isLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit _ _)
  constructor
  · intro h
    obtain ⟨j, -⟩ := exists_glue_iso ι κ T h
    exact TwoSummandAlgebra.Splitting.exists_diagonal ℂ (A := Mon.mk A) t hA (j.symm ≪≫ u)
  · rintro ⟨b', e, ⟨hb'⟩, -⟩
    obtain ⟨j⟩ := TwoSummandAlgebra.Splitting.nonempty_iso_of_involution ℂ
      (A := Mon.mk (glue ι κ T)) (B := Mon.mk A) t (isCondensable_glue ι κ T hb) hA u
      (e ≪≫ hb'.isLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit _ _))
    let e' : glue ι κ T ≅ A := (Mon.forget P).mapIso j
    have : IsMonHom e'.hom := inferInstanceAs (IsMonHom j.hom.hom)
    exact (isGluingAlgebra_glue ι κ T).of_iso e'

end RelativeProduct
end CatLib.FusionCategory
